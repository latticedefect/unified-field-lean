# Gravity's compression and Shannon's, 2027-01-01

Lead (Tom): "the points that compression gravity,, but also information compression shano entroyp".

## Found

| what | where | what it lacked |
|---|---|---|
| `A₊/4 = 2πJ e^y`; a boost by `s` at one spin is a compression by `s` | `LadderCount.lean`: `area_ladder`, `boost_step`, `compression_flip` | areas only; the count only along the golden rungs, where `J` changes (`golden_ladder_count`) |
| `log holeCount` is `A/4` from below, at every spin | `StateCount.lean`: `holeCount_ge`, `holeCount_lt` | one hole at a time |
| Shannon's entropy, its bound, equality | `ShannonGravity.lean`: `shannon`, `Law`, `shannon_le`, `shannon_eq_iff` | no maps between lists of states |
| a function never adds information, an injective one loses none | OpenAI `HeckeWeil/Information/Info.lean`: `info_map_le`, `info_map`, `info_pair` | uniform law only, no amount |
| other entropies under maps | OpenAI `EN/ReadRules.lean`, `MW/Ticket/Cut.lean` (`entropy_cut`, tropical), `BSD/Obs/Shannon.lean` (`joint`); `GibbsSum.lean` (`ent`, `binEntropy_le_ent`) | other objects; no chain rule for a law on a list |
| links of a folding, one common relabelling | `UnfoldedLattice.lean`: `links`, `coupling_eq_link`, `unfold_unique`, `fold_changes_coupling` | no count, no entropy |
| one set of labels for all of space | `Dec31/LatticeWork/Labels.lean`: `axes_fixed`, `labels_fixed` | no count, no entropy |

## Verdict

There are two compressions and they are different. The hole's multiplies the entropy by `e^(−s)`. The fold of the points subtracts a fixed amount, `log |S|` once or at each point. What they share is the chain rule (`shannon_eq_kept_add_lost`).
The join on the hole's side is real: the entropy lost by any map from the larger hole's states to the smaller's is the area lost (`squeeze_loses`). No theorem here turns the hole's compression into the points', and none is claimed.

## Built

- `Fold.lean`: `shannon_eq_kept_add_lost`, `lost_eq_zero_iff`, `lost_le_log`, `lost_unif`, `kept_unif_eq_info`, `lost_ge_card`, `exists_lost_le`.
- `Squeeze.lean`: `squeeze_bounds`, `squeeze_nats`, `closed_floor`, `closed_bounds`, `squeeze_loses`, `code_iff`, `exists_hole`.
- `Points.lean`: `apart_le`, `together_le`, `links_carry`, `uniform_labels`, `coupling_read`, `one_gauge_lossless`, `gravity_labels`.
- `Axioms.lean`.

## Left

1. The laws on the points are on finite lists of configurations. The same for a state of the unfolded lattice (`HU N`, a density on the gauge set) needs the entropy of a density and the infinite group `W`: the mean entropy of the labels given the
   folded points, finite or not, is not computed.
2. `holeCount` has its two levels put in (`StateCount.lean`). A process that squeezes a hole, and where the lost entropy goes, are not here.

## Searches

`scripts/search_tree.sh find`: compression, entropy, conditional entropy, fold, links, decimation, bits. `rg -i` over `Vendor`, `Ports`, `intake`, `Theorems`, `Solutions`, `Definitions`, `docs`, `dag/plans`: shannon, conditional entropy, condEntropy,
chain rule, entropy with fibre / map / comp, code length, redundancy, holographic, negMulLog, klDiv, relative entropy, lossless, lossy, information lost, mutual information, squeeze, Bekenstein, Landauer, Page curve, common relabelling,
quantiser, distortion. Not found is the result of these searches, not a proof of absence.
