# Forms in every dimension, and torsion (item 39)

2027-01-01. Two questions. (1) Is every law of gravity that is a form, in `n` dimensions, a sum of our `Resp`, and Lovelock's list once it turns with the frame? (2) With torsion allowed, what does such a law say of it?

## Found in our tree, before any Lean
| idea | ours | missing |
|---|---|---|
| a universe with torsion | `Dec29/TorsionBounce/{TorsionBounce,Metric}` (`friedmann_torsion`, `sheared_einstein`, `cell_spinFluid`, `bounce_free`), entry `@torsion` | the term `−S/a⁶` is put in as a fluid, not derived |
| the connection without torsion is unique | `Dec24/GravityLaw/BianchiNine/Frame` (`christoffel_unique`, `christoffel_frame`), `Covariance/Curvature` (`gammaM_unique`) | connections with torsion |
| curvature from a frame and its connection | `Dec26/DiracTwistor/FrameCurvature` (`FrameAt`, `riemM_frame`), `DiracCurved` (`spinConn`, `spinOmega`, `gamma_parallel`), `TwoHands`, `TwoHandsAlgA` (`t_torsion`) | all of them with torsion zero |
| spin and torsion on paper | `docs/thesis_ch12…md` §12.1.6, §12.1.6b, §12.5.1; `intake/…/finite_floor_free_boundary_scalar_shear_diagnostic.md` | "conditional on the spin-fluid averaging" |
| a law that is a form, `n = 4` | `Jan01/FromSymmetry/{Natural,FluxEmpty,Bend}` (`IsForm`, `TurnsForm`, `form_split`, `flux_einstein`, `natural_empty`) | `n` dimensions, torsion |
| coefficients that use no direction twice | `Dec31/CascadeBoxes/OnlyFourAll` (`Resp`, `resp_zero`, `only_four_all`) | that a form gives them |
| Lovelock's first two tensors, the antisymmetric delta | `OnlyFour` (`gd`, `lov1`, `lov2`, `lov2_const`, `ways`, `second_vacuum`) | every order, and why only these |
| turns | `FromSymmetry/{TwoNumbers,Groups}` (`Turn`, `half`, `mix`, `Enough`, `Special`, `Lorentz`, `slant_exists`, `slant_numbers`) | mirrors |

Searched and not found in Lean: contorsion, Weyssenhoff, Einstein–Cartan, generalized delta, Levi-Civita symbol (`lc` in `Jan01/LeadJoins/Across` at `n = 4`), invariant tensor (only for a gauge algebra, `YM/Next/MAXWELL/Simple`), Pontryagin (no form of it in gravity), tetrad, axial current.

## Proved (all built, standard axioms)
**Forms in `m + 1` dimensions, nothing asked of how a law depends on the curvature.**
- `Pairings`: `sum_pairings`. A form on `m` directions is the sum over all ways to pair some of them: each pair brings one curvature, each direction alone its own vector.
- `Every`: `form_resp`. Its table is a sum of our `Resp` of the orders `0` to `m/2`.
- `Turned`: `lovelock`. If it turns with the frame, mirrors too, the table is `∑ α_k` (Lovelock's tensor of order `k`), any signs. `one_volume`: a table with as many places as directions is a number times the volume. `Lovelock`: `lovR n k`, with `lovR_one`, `lovR_two` = the tree's `lov1`, `lov2`.
- `Laws`: `lovelock_there`. Every such sum is the table of such a law, so the list is exact.
- `MirrorNeeded`: `mirrors_needed`. **The claim without mirrors is false**: in six dimensions `θ_a ∧ tr(Ω∧Ω)` is a form, turns under every turn of determinant one, and is not in the list.
- `OnlyFourSym`: `only_four_symmetry`, `only_four_lorentz`. From three dimensions on: waves in empty space, and every law that is a form, turns (determinant one only) and reads the curvature has exactly one empty space of constant curvature, if and only if the dimension is four.

**Torsion.**
- `Tensors`: `odd_zero`, `pair_even`: what special relativity keeps with 3, 4, 5 places (the boost by 3, no half-turn with time in it, no complex frames).
- `Plane`: `frame_blind` (a law of the directions of the frame does not read torsion), `plane_only` (a law of its planes reads nothing else). `Detect`: `plane_detects`, `plane_fixes`: if it reads any torsion it is zero only without torsion.
- `Cartan`: `cartan_empty`. On every space-time with every differentiable connection that keeps the metric: both laws zero ⟺ no torsion and `Ric = c g`. `Exists`: `laws_exist`, `einstein_cartan_empty`. `Second`: `cartanPlane_table`, Cartan's law is `−12` times `cartanL`.
- `Connection`: `conn_unique`, `tors_zero_iff` (back to `gammaM`), `einA_gamma`, `cartan_second`.
- `Universe`, `Bounce`: `torsion_is_fluid`, `friedmann_of_spin`, `spin_bounce`, `spread`, `aligned_half`, `poplawski`. **This closes the "Not here" of `TorsionBounce`**: its term `−S/a⁶` is the spin, `S = 2πG|w|²`.

## The coefficient
`S = 2πG|w|²`, `|w|²` the mean square of the spin in the volume 1. Spins all one way: exact, no average. `n` spins of ½ one way: `8πG n²/16`, cell `3/(16m²)`. Popławski's `8πG n²/32` is `|w|² = n²/8`, half of that. His factor is not derived here: it lies in how his source averages the square of the spin. It is not the average over directions, which gives `n²/4` (`every_direction`).

Assumed of the average (`spread`): one metric for all directions, Einstein's tensor averaged over the directions with the metric fixed. That the momentum of the spin fluid at rest is `ρu` alone is by hand: `s_ab u^b = 0` and the matter falls freely.

## Triviality check
- `cartan_empty` names neither zero torsion nor Ricci in its hypotheses, and `laws_exist` satisfies all of them.
- `plane_detects` needs `B a b = −B b a`. By hand: without it `T_a = θ_a ∧ u` is a torsion that the symmetric law does not see.
- `only_four_symmetry`: from five on the law with two empty spaces is Lovelock's first plus second (`second_vacuum`).
- `einA_gamma` and `torsion_is_fluid` are in the tree's own `einsteinTensor` and `Friedmann.perfectFluid`; `spin_bounce` is about `sheared G M S 0` itself.

## Left
- Done since (`Electron`, `Field`): Dirac's electron as the dust (`electron_turns`), and Dirac's field as the source, whose spin is antisymmetric in all three places (`field_no_turn`: no turn). Left of it: the other parts of Einstein's equation for that field, and that a solution exists.
- Shear together with spin, and a closed universe.
- The two equations from an action.
- Without mirrors: the full list in dimensions 6, 10, … By hand the further laws are those with traces of even powers of the curvature, only when the dimension is two more than a multiple of four.

## Ledger of the outside files (github.com/emad-ii/physics), read whole
| file | what it proves | verdict |
|---|---|---|
| `Derivations/FourDimensions` | one class of laws for every dimension, `uniform_only_four` | the question of `only_four_symmetry`; his class has a fixed constant `H` and a law assumed to detect torsion; above four he uses explicit laws, no classification |
| `Cartan/Coefficients` | a form on three slots is affine in the two-forms, by polynomials in the entries | replaced by `sum_pairings`, any `m`, no polynomials |
| `Cartan/Invariant`, `Equivariance` | tensors with four places kept by special relativity, through complex boosts; the sign `−1` | replaced by `pair_even` (real, one boost) |
| `Cartan/Curvature` | torsion and curvature in a moving frame, contorsion, first Bianchi identity | ours in coordinates: `Connection` |
| `Cartan/Restrictions`, `Response`, `Vacuum` | his two laws give Einstein and no torsion; the explicit laws; a curved example | `cartan_empty`: detection proved, not assumed |
| `Dimension/Naturality`, `Torsion`, `Uniqueness`, `Fields` | determinant laws with one and two curvatures, their torsion law, de Sitter in every dimension, the comparison | `pairLaw`, `cartanPlane`; nothing further needed |
| `Frame/Planes`, `Geometry`, `Pairing`, `Configuration` | the algebra of the detector (`cartanL`); five labels, a counting reflection, reports and uniqueness of a list of answers | only the detector is of use; the rest is his bookkeeping |
