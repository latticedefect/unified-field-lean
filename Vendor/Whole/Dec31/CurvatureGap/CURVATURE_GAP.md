# Curvature against the pull of the action: the proof on paper

The gauge group is curved, and the curvature pushes the links back to forgetting: the Ricci curvature of `SU(N)` is `N/2` in the metric `Re Tr(X Yᴴ)`. The action pulls each link towards its neighbours. As long as the curvature is larger than the pull, the grid has a gap, its loops fall with their area,
Poincaré's inequality holds with one share for every slab, and the partition function has no zeros near the real couplings. Light's group, a circle, is flat, and this argument gives it nothing.

The weight is `exp((β/N) ∑_p Re Tr U_p)`, `β = 2N/g²`. Write `κ = β/N`. No statement below has a hypothesis; the axioms are `propext`, `Classical.choice`, `Quot.sound`.

| statement | range | Lean |
|---|---|---|
| the one-box inequality and one gap for every large box | `0 ≤ β < N²/40`, `N ≥ 1` | `smallBox_curvature`, `uniformGap_curvature` |
| no zeros of the boxes' partition functions near `[0, B]` | every `B < N²/40` | `noZeros_curvature` |
| Poincaré's inequality, share `(N/2 − 20κ)/(N/2 − 6κ)` | `0 ≤ β < N²/40`, every slab | `poincare_every_box` |
| the Wilson loop `R × T` is at most `(N√N/(N²/(4β) − 5)^R)^T` | `0 < β < N²/24`, `N ≥ 2` | `wilson_loop_area` |

With the tree's earlier `11/25` for `SU(2)` (`RH.PatchWide`, from the losses of plaquettes): gap and strip hold for `SU(2)` to `11/25`, `SU(3)` to `9/40`, `SU(N ≥ 4)` to `N²/40` (`gap_ranges`, `noZeros_ranges`).

## Whose is what
* Curvature beats the action at strong coupling: **Shen, Zhu and Zhu**, arXiv:2204.12737. For `|β| < N²/48` in this normalisation they prove the gap, Poincaré's and the logarithmic Sobolev inequality and the infinite volume limit, with a stochastic equation in continuous time. Their theorem is not proved here.
  What is proved is the statement the tree had named after them (`ShenZhuZhuEnds`, the forgetting of a slab's first slice); the other one, `ShenZhuZhu` in `PoincareGap.lean`, is not, though the gap it was used for is.
* The area law for `SU(N)`, `β < N²/24`: **Cao, Nissim and Sheffield**, arXiv:2509.04688, Theorem 1.6 (`1/(8(d − 1))` in their normalisation), from the reduction of **Durhuus and Fröhlich** (1980) and the condition of Shen, Zhu and Zhu.
* Here: a proof in Lean by a walk in discrete steps, with explicit constants. `40` in place of `48` for the gap of the transfer operator comes from the time links rotated away (14 neighbours of a link, not 18); the criterion of Shen, Zhu and Zhu gives the same number there. The mixing in every
  region with every boundary, and from it the strip without zeros, was not found in the papers read.

## 1. The walk of one link (`Frame`, `StepMeasure`, `Walk`)
One link `u` with its neighbours held has the law with density `e^{Re Tr(A u)}`. The directions `ξ_a`, `2N²` of them, resolve the Lie algebra, `∑ ⟨Q, ξ_a⟩ ξ_a = Q`, and

  `∑_a ‖[X, ξ_a]‖² = 2N ‖X‖²` (`curvature_sum`).

A step: `g = h e^{±sξ_a} h⁻¹`, the direction uniform, `h` with Haar's law. Go from `u` to `u g` with probability `σ(w)`, `w = Re Tr(A u (g − 1))`, `σ(x) = 1/(1 + e^{−x})`. Since `σ(w) e^{−w}= σ(−w)`, the walk keeps the law exactly (`walk_inv`).

## 2. One step shrinks every slope (`Path`, `Contraction`, `OneStep`)
Let `f` change by at most `a ‖X‖` along `u e^X`. Start one walk at `u e^X` and one at `u`, and carry the step by parallel transport: `g` at `u`, `e^{−X/2} g e^{X/2}` at `u e^X`. The law of the step does not see the change of frame.

**The curvature.** The ends are `u e^{X/2} g e^{X/2}` and `u g`: to first order they differ by `Y = ½(g⁻¹Xg + X)`, and by the parallelogram law `‖Y‖² + ¼‖[X, g]‖² = ‖X‖²`. So `‖Y‖ ≤ ‖X‖ − ‖[X, g]‖²/(8‖X‖)`; in the mean `‖[X, g]‖²` is `(s²/2N²) · 2N ‖X‖² = s²‖X‖²/N`, and a
step is taken half the time: the slope falls by the share `s²/(16N) = (s²/8N²)(N/2)`.

**The pull.** The two probabilities differ by `σ′(0) = ¼` times the difference of the gains, `s Re Tr(A u ½(Xξ + ξX))`, against `f(ug) − f(u) ≈ s ⟨∇f, ξ⟩`. The sum over the directions gives at most `(s²/8N²) k a ‖X‖` if `A` moves matrices by at most `k`.

Together (`walk_slope`): **new slope ≤ `a (1 − (s²/8N²)(N/2 − k)) + O(s³)`.** Two actions `A`, `B` move one step by at most `(s²/8N²) a ‖A − B‖ + O(s³)` (`walk_compare`).

## 3. The mean of one link (`Smoothing`, `OneLink`)
Run both walks from one point for `n ≈ T/s²` steps. The differences add up to a geometric series; `s → 0`, then `T → ∞`:

  **`|⟨φ⟩_A − ⟨φ⟩_B| ≤ a ‖A − B‖/(N/2 − k)`** (`mean_sub_le`), for every `φ` with slope `a` (smoothed first).

A link lies in six plaquettes, so `k = 6κ`, and one plaquette moves `A` by at most `κ` times the distance it moved: its influence is `τ = κ/(N/2 − 6κ)` (`lipInfl_wilson`).

## 4. The slab, and the gap (`SlabFlips`, `Slab`, `Gap`)
Rotate the time links away. A space link then has one other link in each of two time plaquettes and three in each of four space plaquettes: `14` neighbours. Flip the links one after the other, on functions with slopes (`lip_decay`). With the weight `s^{distance to the first slice}` the row sums are `τ(s + s⁻¹ + 12)`, below `1` for some
`s > 1` as soon as `14τ < 1`, that is **`20κ < N/2`, `β < N²/40`**. Then the far end of a slab forgets its first slice at a rate that does not see the size of the slice; this is `SmallBox N β`, and the tree goes from one box to every large box (`RH.OneBox`).

## 5. Poincaré's inequality (`Poincare`)
Let `P` refresh one link, chosen at random among `m`. It lowers the sum of the slopes by the factor `1 − (1 − α)/m`, `α = 14τ`. `P` is symmetric, and a symmetric step whose powers decay like `rⁿ` on `F` has `⟨F, PF⟩ ≤ r⟨F²⟩` (`share_of_decay`). Since `m⟨F, (1 − P)F⟩` is the sum of the strains, `m` drops out:

  **`(1 − α)(⟨F²⟩ − ⟨F⟩²) ≤ ∑_i strain_i F`**, `strain_i F` the mean variance of `F` in the link `i` with the others held.

## 6. The loop (`TimeChain`, `Loop`)
Hold the space links. The layers of time links are independent of each other, and in a layer a link has `6` neighbours, one for each plaquette. With the weight `s^{distance in one direction}` the row sums are `τ(4 + 2s)`, below `1` for `4β(s + 5) < N²`. So the mean of one link given another at the distance `R` moves by at most `4√N s^{−R}`.
The layer does not see all its links turned by an element `ζ` of the centre; so that mean is within `4√N s^{−R}` of `ζ` times itself, hence at most `4√N/(|1 − ζ| s^R) ≤ N√N/s^R`. The loop `R × T` crosses `T` layers, each in a pair of links at the distance `R`; integrate the layers from the last to the first, each gives the factor.

## 7. The strip (`RegionLaws`, `Mix`, `MixStrip`)
In any region of space links with any boundary, turning one held link `a` puts a factor on the weight that sees at most `24` links next to `a`. The change of the mean of a function `ψ` of links at the distance `≥ n` is the covariance of `ψ` with this factor. Average the links nearer than `n` first: `ψ` does not see them, and by the decay of 4. what is
left of the factor moves by at most a constant times `s^{−n}`. This is `Mix` with one rate for every torus, region and boundary (`mix_curvature`), and `RH.GapToStrip` goes from it to the strip. That chain was written for `SU(2)`; it uses the group only through the mixing, and here it is written for every `N` (`noZeros_of_mixTo`).

The held links near `a` are the same on both sides of the comparison and are written into the weight. Counted as a boundary they would stand next to `a` with a small weight, and the decay would be lost.

## What it does not say
* `40β < N²` is `g²N > 80`: strong 't Hooft coupling. **At a fixed `N` nothing is said at weak coupling**, where the storyboard's fine grids are: `SU(3)` stops at `0.225`, and lattice QCD works near `6`. No continuum limit is taken.
* The curvature `N/2` does not grow with `β` and the pull `20κ` does. Past `β = N²/40` the bound for one link at a time is spent; the weak-coupling gap needs blocks of links, whose pull on each other is weaker than that of single links. That is the open one-box inequality.
* The boxes in 5. are slabs of `n` steps over `(ℤ/L)³` with free ends, no space plaquettes on the first slice. The width of the strip depends on `N` and `B` and is not computed.

## Numbers against the bounds (2026-12-31)
| | measured | bound |
|---|---|---|
| `SU(2)`, `4⁴`, one plaquette, `β = 0.10` | `0.0248 ± 0.0012` (leading order `β/4 = 0.025`) | `0.566` |
| one link, worst of 180 trials, change of the mean over the bound of 3. | `0.39` (`SU(2)`), `0.23` (`SU(3)`) | `1` |
| `SU(2)` slab, smallest share at `β = 0.05`, `0.09` | `0.98`, `0.94` | `0.588`, `0.137` |
