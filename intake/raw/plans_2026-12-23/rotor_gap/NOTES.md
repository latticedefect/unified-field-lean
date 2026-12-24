# rotor_gap (2026-12-23): two-dimensional rotors at zero field, three components or more

The question: classical ferromagnetic rotors with `D = m + 2` components on the torus `(ℤ/L)²`, nearest-neighbour coupling `β`, no
field. Exponential decay of `⟨s x · s y⟩`, uniformly in `L`, for `D ≥ 3` and every `β`.

The Lean is in the tree: `Vendor/Whole/Dec23/RotorGap/`, modules `Vendor.Whole.Dec23.RotorGap.*`, namespace `RH.RotorGap`, on
`RH.RotorLeeYang` (`Rotor`, `rotorMeasure`, `spins`, `pairE`, `ev`, `comp`, `dotR`, `ddlogZ`), imported and not changed. `Axioms.lean`
prints the axioms of its theorems into `axioms.out`.

## The result

| Theorem | Statement |
|---|---|
| **`rotorGap2D`** | `RotorGap2D (k + 1)` for every `k`: for `D = k + 3 ≥ 3` components and every `β ≥ 0` there are `A, μ > 0` with `|⟨s x · s y⟩| ≤ A e^{-μ d(x, y)}` for every `L ≥ 1` and all sites of `(ℤ/L)²`; no hypothesis |
| `rotorGap2D_ddlogZ` | the same for `‖ddlogZ … x i y j‖`, the quantity of `RH.RotorLeeYang.RotorDecay`, at zero field |
| `plane_decay` | the same for every finite set of sites of `ℤ²`, free boundary, symmetric couplings in `[0, β]` between neighbours |
| `decay_of_smallBox` | `SmallBox m β` (one box) gives the decay, for every `m`, two components included |
| `smallBox` | `SmallBox (k + 1) β` for every `β ≥ 0` |
| `smallBox_high`, `rotorDecayAt_high` | `SmallBox m β` and the decay for `β ≤ 1/162`, every `m` |

`d` is the sum of the distances of the two coordinates on the circle `ℤ/L`. The constants come from existence statements: nothing here
says how `μ` depends on `β`.

## What the record had

- `RH.RotorLeeYang.rotorDecay` (`Vendor/Whole/Dec23/RotorLeeYang/RotorDecayProof.lean`): the decay in a uniform field with `Re z > 0`, every
  graph. Its strong-field averaging (`StrongDecay.lean`) is not used here; its measure, energy and `ddlogZ` are.
- `RH.OneBox` (`Vendor/Whole/Dec23/OneBox/`): a one-box criterion for the 4D Wilson transfer operator. Same shape, other objects.
- `.lake/ym_gap/YMGap/`: `TimeClustering`, `PlaquetteWeightClustering`, `Clustering`, `ClusterBound` (gauge theory, small coupling);
  `CommutatorForm`, `TwoAxis`, `FourthWard`, `CommutatorBound`, `TwoSidedWard`, `MixedWard`, `PairTrade`, `RemainderBound`,
  `StiffnessIteration`: the fourth-order Ward identity of the O(n) model carried over to plaquette twists. They describe OpenAI's Lean proof
  of the O(n) decay (`ClassicalON`), as does `.lake/ym_gap/SCOUT_2026-11-18.md` (rows S6, S7).
- `intake/raw/openai_bridge/CONTENTS.md` (family 215) and `intake/raw/openai_knp/formalization.yaml` name that proof
  (`OAI.ClassicalON.main`). Its source is not in this repository, and the folder the notes point at is no longer on this disk.
- `intake/raw/yangmills_ym/submissions/openai-20261028/provenance/lgt/LGT/MassGap/StrongCoupling.lean`: Dobrushin's argument for lattice gauge
  theory at strong coupling.
- `intake/raw/plans_2026-12-18/seth_wilson_notes/`: `DobrushinShlosman.lean` and `Dobrushin/Tilted*.lean`, for `SU(2)` plaquettes.
- No Simon, Lieb, Griffiths or Ginibre inequality was found, in Lean or in the notes, over `Vendor`, `Ports`, `intake/raw`,
  `.lake/ym_gap/YMGap`, `dag`, `docs`, `paper`, `LIVE_PROOF.md`; Lee–Yang for Ising spins is there (`RH.Ruelle.NSpinFull`).

## Outside proofs, read on 2026-12-23

The statement is not new. Two proofs were public before this folder:

- OpenAI, "Exponential decay in two-dimensional classical O(n) models" (23 September 2026), with Lean at
  `github.com/openai/math`, `lean/OAI/Probability/ClassicalON` (free boundary, finite subgraphs of `ℤ²`). Read as web pages, through a
  tool that restates a page: the main file and the three sections of the text, the statement file, the list of the Lean files. The Lean
  itself was not read or built.
- J. Ding, F. Huang, P. Yang, "Exponential decay for the two-dimensional Heisenberg model", arXiv:2611.04908 (v2, 16 December 2026), by a
  loop soup on the metric graph. The abstract page and about half of the text, the same way. It is not used.

Nothing was copied or downloaded. Taken from the first: the fourth-order inequality for a family of functions, and the half-turn of the
inner side of an annulus with the bound from a curvature. What is done differently here:

| Step | There | Here |
|---|---|---|
| fourth-order identity | a gauge change by noncommuting rotations, to fourth order, with a symmetry argument | three exact integrations by parts, with local terms chosen so that nothing is left over (`ward_four`) |
| fixed spins | two poles | any configuration |
| test functions | Fourier modes, `log N` | cells at the scales `1, 2, …, 2^{n-1}` with the phase `e^{i 2^j ang}`: only Lipschitz bounds, cost `n` against `n²` |
| after the annulus | sign clusters, association of the amplitudes, independence of disjoint annuli, a sum over coarse paths, reduction to `n = 3` | the mean of one spin given the outside contracts by `ε` per dyadic annulus (`mean_step`), then one inequality of Simon and Lieb (`simon_lieb`) |
| graph | finite subgraphs of `ℤ²` | any finite graph that is a piece of `ℤ²` near each site: tori and subgraphs |

M. Aizenman and B. Simon, "Local Ward identities and the decay of correlations in ferromagnets", Commun. Math. Phys. 77 (1980) 137–143:
only its abstract, as restated by search results. The exact inequality of that paper was not checked, so nothing here is attributed to it.

## The proof, module by module

| Module | What it does |
|---|---|
| `SignCone` | `sign_lieb`: for signs with couplings `K ≥ 0`, `x ∉ A`, `y ∈ A`, `⟨σ x σ y⟩ ≤ ∑_{b ∉ A, c ∈ A} K b c ⟨σ x σ b⟩ ⟨σ c σ y⟩_A`, the last factor with the couplings inside `A` alone; `sign_mono` |
| `Splice` | some spins held fixed (`splice`), rotations, integration by parts (`ibp`) |
| `Ward` | `ward_four` |
| `Stiffness` | `family_bound`: the response to the commutator form of a family is at most its cost |
| `Window`, `Cells`, `Cost` | the cells, and `fam_bound`: the cost is linear in the number of scales |
| `Annulus` | `ang_resp_le`: the response of a large annulus to a rotation of its inner side is at most `δ` times the partition function |
| `HalfTurn` | `half_turn`: a half-turn of the inner side changes the partition function by a factor in `[1 - ε, 1 + ε]` |
| `Contraction` | `mean_le_pow`: the mean of the central spin given any spins outside radius `N₀ 2^K` is at most `ε^K` |
| `SimonLieb` | `simon_lieb`: the inequality for rotors with any number of components |
| `SmallBox` | the two-point function, `SmallBox`, the criterion, and `smallBox` |
| `TorusGap` | the torus, `RotorGap2D`, `rotorGap2D` |

Where three components are used: `gA, gB, gC` with `[gA, gB] = gC` rotate the planes `(1, 2)`, `(2, 0)`, `(0, 1)`. With two components
there is one plane and no commutator. Where two dimensions are used: an annulus of radius `N` has of order `N²` couplings and the
gradients of the test functions are of order `1/N`.

## The form of the Simon–Lieb inequality

For every number of components, `simon_lieb_cond`:
`E[s_x⁰ s_y⁰] ≤ ∑_{b ∉ A, c ∈ A} J_bc E[s_x⁰ s_b⁰ G_c]`, `G_c = farG J A c y ≥ 0`, a function of the spins of `A` with `E[G_c] ≤ E[s_c⁰ s_y⁰]`.
It is obtained by conditioning on the sizes of the first components and on the other components: the signs are then an Ising ferromagnet.
From it, `simon_lieb`: `E[s_x⁰ s_y⁰] ≤ ε ∑ J_bc E[s_c⁰ s_y⁰]` when `ε` bounds the mean of `s_x⁰` given any spins outside a box. The product
form with the free two-point function of the box, `∑ J_bc ⟨s_x · s_b⟩_B ⟨s_c · s_y⟩`, is not proved here for `D ≥ 3`.

## Quick test

`scratch/check_identities.py`, output `check_identities.out`: `ward_four` by quadrature on two free spins and two fixed ones, `D = 3`
(difference `8e-15`) and `D = 4` (difference `1e-8`, coarser rule); `sign_lieb` and `sign_mono` by exact sums on 400 random systems of up
to eight signs (no violation beyond `1e-15`). It tests the identities, not the gap.

## What it does not say

- No rate: `μ` is not computed, and the expected `e^{-2πβ/(D-2)}` is not touched.
- Only the two-point function of the spins. The gap of the transfer operator on all observables, uniqueness of the infinite-volume state
  and the continuum limit are not here.
- The converse, from the decay to `SmallBox`, is not proved. For `D ≥ 3` both hold at every `β`.
- On the torus with `L = 2` the two neighbours in a direction coincide and are coupled once, by `β`; for `L = 1` there is no coupling.
- `D = 4` is `SU(2)` (`RH.RotorLeeYang.map_toSU`), so `rotorGap2D 1` is the two-point decay of the two-dimensional principal chiral
  model of `SU(2)`; the translation to `½ Re tr (U_x U_y⁻¹)` is not written.
- Nothing about gauge fields in four dimensions: an annulus there does not have the count of couplings used in `Cost`.
