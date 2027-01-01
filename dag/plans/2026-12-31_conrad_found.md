# Conrad's condition at every x: what the tree has (2026-12-31)

Tom: "search what we have for conrads very very well before taking the moments". Searched: every Lean file, intake, notes,
receipts, paper, verification (`rg -i "deep ?rh|deep riemann|conrad|kuo.?murty|goldfeld|partial euler product|sharpEuler|PsiLittleO"`,
then pair correlation, Montgomery, Littlewood, linear independence, zero spacing). No pair correlation, no linear independence of
ordinates, no higher moment of the zero sum anywhere.

| # | What | Where | Status | What it says about the pointwise condition |
|---|---|---|---|---|
| 1 | `deepRH_iff`, `sharpEuler_iff_psiLittleO_primitive` | Dec31/DeepLine/DeepEquiv | proved | Euler products on the line ⟺ `ψ₀(χ, x) = o(√x log x)` |
| 2 | `deepRH_almost_every_primitive`, `block_sq_le`, `ae_block_le` | Dec31/DeepLine/AlmostDeep | proved | mean square (Cramér): exceptional log-measure in `[X, 2X]` ≤ `C/(ε² log² X)` |
| 3 | `avgPsi_littleO_primitive`, `avgPsiT_littleO_primitive` | Dec31/DeepLine | proved | on a window `[x, 2x]`, `O(√x)`, every height |
| 4 | `flowPix_bound`, `psiLittleO_iff_uniformStop` | intake hecke_touch/StoppedHole.lean (not ported) | proved in Nov, 0 sorry | flowed pixel over `[x, (1+δ)x]` ≤ `K/(δ log x)`; Conrad ⟺ uniform in `δ ∈ (0, 1]` |
| 5 | `squash_littleO`, `flow_squash` | intake hecke_touch/SquashHeight.lean (not ported) | proved in Nov | zeros up to `H` with `log² H = o(log x)` are harmless; the problem is the zeros between there and `√x log x` |
| 6 | `level_deepRH`, `deepRH_every_level`, `no_single_frobenius` | Nov21/GeometricClock | proved | deep RH on the critical circle at every prime level: finitely many clocks, each a power of one Frobenius, bounded partial sums; for `ζ` the clocks are not powers of one Frobenius |
| 7 | pages 2–5 of the tower, crush and vanishing tests | hecke_touch NOTES §§ "Deep RH on the tower's pages", "Crushing", "Shrinking the crush" (scratch) | numbers | the clocks mostly add (`h^0.64`–`h^0.93`); a fixed crush is GRH; every vanishing crush is worse than the line |
| 8 | `DeepRHChar` (= `DRH_for_comparator` verbatim), `ClockSum`, Conrad's step `primeSeriesRight_of_ne_zero_limit` | Nov21/DrhChallenge, verification/comparator/Challenge.lean | statement; doors proved | with 1, `DeepRHChar` ⟺ Conrad for every primitive `χ` |
| 9 | `DeepRHZeta` (= `DRH_zeta_for_comparator` verbatim) | Nov21/DrhChallenge; proved as `RH.PrimonGas.deepRHZeta` | proved | the comparator's `ζ` deep statement is closed |
| 10 | `DeepRHCentre`, `density_centre_asymptotic` | Dec28/DensityFabric/DeepCentre | named hypothesis | Kuo–Murty/Goldfeld: deep RH at the centre for `L(E, s)` gives the rank; same `o(√x log x)` |
| 11 | `G_littleO_of_deepRH`, `G_bigO_of_grh` | intake alpo_digest/DigestLinks | proved | Alpöge's digest quantity is downstream of deep RH, GRH strength |
| 12 | `L(η)` products to `10⁸`, error `≈ (log x)^{−0.73}` | compute/receipts/2026-10-30_deep_bridge | numbers | consistent with deep RH, no proof |

## The gap, the same in every form

- **Flow (4):** the flowed pixel is `≤ K/(δ log x)`, and the pixel differs from it by at most about `δ √x` (ψ₀ moves by `≤ log x` per unit).
  A `δ` with both small needs `1/log x ≪ δ ≪ 1/√x`: no such `δ`.
- **Measure (2):** each exception forces an interval of log-length `≈ ε/√X`; the mean square allows `1/log² X` of them per block.
- **Heights (5):** zeros below `e^{o(√log x)}` are harmless; deep RH is the cancellation of the zeros from there to `√x log x`.
- **Frobenius (6, 7):** with finitely many clocks, powers of one Frobenius, it is proved; `ζ`'s clocks are not, and on the tower they add.

All four are one statement: the phases `x^{iγ}` of the zeros between `e^{√log x}` and `√x` cancel pointwise, not only on average.
The mean square sees pairs `γ − γ′`; closing `1/log x` to `1/√x` needs `k`-fold coincidences `γ₁ + … + γ_k ≈ γ′₁ + … + γ′_k` for
`k ≈ log x`, which is the moments route.

## The moments route (Tom: "Moments route")

`Vendor/Whole/Dec31/DeepLine/Moments.lean`, standard axioms, join 730: `SubGaussianMoments χ` (named, open) → Conrad at every `x`
(`psiLittleO_of_subGaussian`) → deep RH on the whole line (`deepRH_of_subGaussian`); `k = 1` proved (`moment_one_le`). CASCADE's "all moments"
(github.com/emad-ii/physics `Derivations/FlowSymmetry.lean` `allMoments`) is a thermal Wick statement, not this bound.
