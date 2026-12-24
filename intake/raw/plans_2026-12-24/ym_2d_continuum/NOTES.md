# ym_2d_continuum (2026-12-24): the 2D tori and their limits as one object

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

Brief: `intake/raw/plans_2026-12-23/stitch_review/briefs/ym_2d_continuum.json`. Candidates Y2-08, Y2-11, Y2-12, Y2-13,
Y2-14, Y2-15, Y2-26 (`keep`) and X1-13 (`fix`, built from the checker's corrected statement) were all built. Nothing was
dropped. 68 theorems and 5 definitions; `Axioms.lean` prints the 68 theorems, all `[propext, Classical.choice, Quot.sound]`
(`axioms.out`).

## Where the Lean is

Five modules, namespace `RH.TorusContinuum` (new):

- `Vendor/Whole/Dec24/TorusContinuum/HeatTorus.lean` (`Vendor.Whole.Dec24.TorusContinuum.HeatTorus`), Y2-08. Imports
  `Vendor.Whole.Dec22.YangMillsTheta.ContinuumLimit`.
- `Vendor/Whole/Dec24/TorusContinuum/EdgeTorus.lean` (`...EdgeTorus`), Y2-11 and Y2-12. Imports
  `Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit`, `Vendor.Whole.Dec18.SethWilsonNotes.BrandtLoops`.
- `Vendor/Whole/Dec24/TorusContinuum/SpectralTorus.lean` (`...SpectralTorus`), Y2-13 and Y2-14. Imports
  `Vendor.Whole.Dec23.OneBox.Flux`, `Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.LogConvexGap`,
  `Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin`.
- `Vendor/Whole/Dec24/TorusContinuum/SO3Lattice.lean` (`...SO3Lattice`), Y2-15 and X1-13. Imports
  `Vendor.Whole.Dec22.HartnollAdelic.SO3Torus`, `Vendor.Whole.Dec22.YangMillsTheta.GenusZeta`,
  `Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit`.
- `Vendor/Whole/Dec24/TorusContinuum/Restate.lean` (`...Restate`), Y2-26. Imports SO3Lattice and
  `Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CylinderCorr`.

Each was compiled with `lake env lean` and built with `lake build <module>` (peak 6.0 to 7.1 GB). No theorem has a
hypothesis beyond those in its statement; none uses a `Prop` door left open.

Two names differ from the brief. Y2-14 proposed `RH.OneBox.Spectral.sq_succ_le` and `RH.OneBox.Spectral.ratio_le`; they are
`RH.TorusContinuum.spectral_sq_succ_le` and `spectral_ratio_le`, so the module keeps one namespace. X1-13 proposed
namespace `RH.YangMillsTheta`; `ymGenusSO3` and the rest are in `RH.TorusContinuum`.

## HeatTorus.lean (Y2-08): ym_gap's heat-kernel torus is the continuum torus

- `heat_Z c hc A`: `(YangMills.TorusTwoD.heat c hc).Z A = RH.YangMillsTheta.ymTorus (c * A / 4)`.
- `heat_s`: `(heat c hc).s 1 = ymTorus (c / 4) - 1`.
- `ymTorus_P_le`: ym_gap's `heat_P_le` on `ymTorus`: for `L ≥ 1`,
  `2 log ymTorus(c·L²/4) − log ymTorus(c·L·2L/4) ≤ 2 (e^{−(c/4)·3})^{L²−1} (ymTorus(c/4) − 1)`.
- `wilsonWeights_Z`: `(wilsonWeights (x/2) _).Z A = ∑' k, RH.YangMillsTheta.weight k x ^ A` (rfl).
- `tendsto_wilsonWeights`: `b → ∞`, `A/(2b) → t > 0` give `(wilsonWeights (b/2) _).Z A → ymTorus t`.
- `tendsto_wilsonWeights_heat`: the same limit written `(heat (4t) _).Z 1`.

Joins: ym_gap's `YangMills.TorusTwoD` (`heat`, `Weights.Z`, `Weights.P`, `heat_P_le`) and `RH.WilsonTorus.wilsonWeights` with
`RH.YangMillsTheta.ymTorus` and `tendsto_tsum_weight`. ym_gap's heat torus is now the function whose area transform is
`Γ(s) ζ(2s)` (`mellin_ymTorus`), and it is the limit of ym_gap's Wilson torus.

## EdgeTorus.lean (Y2-11, Y2-12): the Hecke-edge torus

- `heckeEdge_zero`, `heckeEdge_one`: `H_0 = 1`, `H_1(η) = 1/cosh η`. `sech_le_one`, `sech_lt_one` (η > 0).
- `edgeWeights η hη : YangMills.TorusTwoD.Weights`, `a k = RH.WilsonHecke.heckeEdge k η`, `q = 1/cosh η`
  (`le_q` from `heckeEdge_le_sech_pow`, summable against the geometric series). `edgeWeights_Z` (rfl).
- `wilson_le_edge`: `r1 β = 1/cosh η`, `β, η > 0` give `decayRatio k β ≤ heckeEdge k η` for every `k` (k = 0, 1 equal;
  k ≥ 2 from `RH.WilsonEdgeODE.wilson_sandwich`).
- `wilson_Z_le_edge`: `(wilsonWeights β hβ).Z A ≤ (edgeWeights η hη).Z A`, `A ≥ 1`.
- `r1_matched_half`: `r1 (matchedCoupling q / 2) = 1/cosh (rapidity q)`, `q > 1`.
- `lattice_le_edge q m n`: `torusZ m n (matchedCoupling q) 0 / Zβ(..)^{(m+1)(n+1)} ≤ (edgeWeights (rapidity q) _).Z ((m+1)(n+1))`;
  `heckeSquare_le_edge` is its `N × N` case.
- `cusp_Z_le_edge`: `|λ| ≤ 2√q`, `q > 1`, `A ≥ 1` give
  `∑' k, (|heckeSeq q λ k| / heckeSeq q (q+1) k)^A ≤ (edgeWeights (rapidity q) _).Z A` (from `RH.BrandtLoops.cusp_over_vacuum`).
- `tendsto_cosh_sub_one`: `(cosh u − 1)/u² → 1/2` on `𝓝[≠] 0`; `tendsto_cosh_mul_sub_one c`: `(cosh(cη) − 1)/η² → c²/2`.
- `sum_sq_sub_two_mul x n`: `∑_{j<n} (x − 2j)² = n x² − 2x n(n−1) + 2n(n−1)(2n−1)/3`.
- `boostChar_sub`, `continuous_boostChar`, `boostChar_at_zero` (`B_k(0) = k + 1`).
- `tendsto_boostChar_sub k`: `(B_k(η) − (k+1))/η² → k(k+1)(k+2)/6` on `𝓝[≠] 0`.
- `tendsto_one_sub_heckeEdge' k` (on `𝓝[≠] 0`), `tendsto_one_sub_heckeEdge k` (on `𝓝[>] 0`):
  `(1 − H_k(η))/η² → k(k+2)/6`. At `k = 1` this is `HeckeLimit.tendsto_one_sub_sech`.
- `tendsto_pow_of_rate`: `f > 0` eventually, `f → 1`, `A (f − 1) → L` give `f^A → e^L`.
- `tendsto_heckeEdge_pow`: `η → 0` (`𝓝[≠] 0`), `A η²/6 → t` give `H_k(η)^A → e^{−k(k+2)t}`.
- `tendsto_edge_torus'` (`𝓝[≠] 0`), `tendsto_edge_torus` (`𝓝[>] 0`, the brief's form): `(edgeWeights η _).Z A → ymTorus t`
  for `t > 0`, by dominated convergence with bound `e^{−tk}` (`H_k^A ≤ (sech^A)^k`, `sech^A → e^{−3t}`).
- `tendsto_edge_torus_hecke`: in the degree, `q → 1⁺`, `A (½ log q)²/6 → t` (through `tendsto_rapidity`).
- `hecke_edge_squeeze`: for `q → 1⁺`, `A = (m+1)(n+1)`, `A (½ log q)²/6 → t > 0`: the Hecke-matched lattice torus is below the
  edge torus at every index, and both converge to `ymTorus t` (`tendsto_hecke_torus`, `tendsto_edge_torus_hecke`).

Joins: `RH.WilsonHecke` (`heckeEdge`, `heckeEdge_le_sech_pow`), `RH.BoostRotation.boostChar`, `RH.WilsonEdgeODE.wilson_sandwich`,
`RH.BrandtLoops.cusp_over_vacuum` (the Ramanujan modes of the Brandt and Hecke side) with ym_gap's `Weights`,
`RH.MigdalJoin.migdal_torus`, `RH.YangMillsTheta.heckeSquare`, `tendsto_hecke_torus` and `ymTorus`. The Ramanujan edge is a 2D
torus above both the Wilson torus and every cusp torus, and it has the continuum limit of the lattice torus, with the same
normalisation `A (½ log q)²/6`.

## SpectralTorus.lean (Y2-13, Y2-14): OneBox's `Spectral` and Seth's log-convexity on the 2D tori

- `weights_spectral W`: `RH.OneBox.Spectral W.Z` for every `W : YangMills.TorusTwoD.Weights` (`λ_j = a_j`).
- `weights_double`: OneBox's `Spectral.double` on `W.Z`: `n ≥ 2`, `v ≤ 1/8`, `1 − v ≤ Z(2n)/Z(n)²` give
  `1 − (2/3) v² ≤ Z(4n)/Z(2n)²`.
- `weights_log_le`: `p log Z(q) ≤ q log Z(p)` for `2 ≤ p ≤ q` (OneBox's `Spectral.log_le`, applied to `Z` reset to `1` below 2).
- `torusZ_spectral hβ m`: `Spectral fun T => YMCentre.Toy2D.torusZ m (T − 1) β 0`, `λ_k = (κ_k Z_β)^{m+1}`.
- `latticeZ_spectral hβ hL`: `Spectral fun T => RH.MigdalJoin.latticeZ β L T`, `λ_j = W_j(β/2)^L`.
- `torusZ_swap`: `torusZ m n β tw = torusZ n m β tw` (β > 0, any twist). `latticeZ_swap`: `latticeZ β L T = latticeZ β T L`.
- `spectral_sq_succ_le`: `Spectral z`, `n ≥ 2` give `z(n+1)² ≤ z(n) z(n+2)` (Cauchy–Schwarz on finite partial sums).
- `spectral_ratio_le`: `Spectral z`, `c > 0`, `z(s+2)² ≤ K (c²)^s` at arbitrarily large `s` give `z 3 ≤ c z 2`
  (`YMCentre.LogConvexGap.seq_ratio_le` on `k ↦ z(k+2)`).
- `box_ratio_le`: the same for `Z · a b d` of any `RH.OneBox.Box Z`.
- `weights_sq_succ_le`, `latticeZ_sq_succ_le`: log-convexity of `W.Z` in the area and of `latticeZ β L` in the time period.

Joins: Dec23 `RH.OneBox` (`Spectral`, `Spectral.double`, `Spectral.log_le`, `Spectral.nonneg`, `Box`) with ym_gap's
`TorusTwoD.Weights`, Seth's `YMCentre.Toy2D.torusZ` / `RH.MigdalJoin.latticeZ`, and Seth's converter
`YMCentre.LogConvexGap.seq_ratio_le`. The converter's log-convexity hypothesis is a consequence of `Spectral`, so it applies to
OneBox's box partition functions.

## SO3Lattice.lean (Y2-15, X1-13): SO(3) in two dimensions, every genus

- `hasSum_latticeSO3 hβ m n`: `HasSum (fun j => cHat β (2j)^{(m+1)(n+1)}) ((torusZ m n β 0 + torusZ m n β 1)/2 / Zβ β^{(m+1)(n+1)})`.
- `tendsto_latticeSO3`: `b → ∞`, `(m+1)(n+1)/(2b) → t > 0` give that flux average `→ RH.YangMillsTheta.ymTorusSO3 t`.
- `tendsto_hecke_torus_twisted`: the twisted lattice torus at `matchedCoupling q` `→ ymTorusTwisted t` as `q → 1⁺`,
  `A (½ log q)²/6 → t`. `tendsto_hecke_SO3`: the flux average at the matched coupling `→ ymTorusSO3 t`.
- `ymGenusSO3 g t := (ymGenus g t + ymGenusTwisted g t)/2`, `genusHeatSO3 g t := (genusHeat g t + genusHeatTwisted g t)/2`.
- `summable_genus_twisted`.
- `hasSum_ymGenusSO3 g ht`: `HasSum (fun j => ((2j+1 : ℕ) : ℝ)^{2−2g} e^{−4j(j+1)t}) (ymGenusSO3 g t)`.
- `hasSum_genusLatticeSO3 hβ g n`: `HasSum (fun j => ((2j+1 : ℕ) : ℝ)^{2−2g} κ_{2j}(β)^{n+1}) ((genusZ β g n 0 + genusZ β g n 1)/2 / Zβ β^{n+1})`.
- `tendsto_genusSO3 g`: `b → ∞`, `(n+1)/(2b) → t > 0` give `(genusZ b g n 0 + genusZ b g n 1)/2 / Zβ b^{n+1} → ymGenusSO3 g t`.
- `mellin_genusHeatSO3 g`: `0 < Re s`, `3/2 < Re s + g` give
  `mellin (genusHeatSO3 g) s = (1 − 2^{−(2s+2g−2)}) Γ(s) ζ(2s+2g−2)` (Mathlib's `hasSum_mellin` with coefficients
  `((1 + (−1)^k)/2)(k+1)^{2−2g}`, then `SO3Torus.hasSum_odd_zeta` at `w = 2s + 2g − 2` through `GenusZeta.genus_term`).
- `ymGenusSO3_one : ymGenusSO3 1 = ymTorusSO3`, `genusHeatSO3_one : genusHeatSO3 1 = heatTraceSO3`,
  `genusHeatSO3_eq : genusHeatSO3 g t = e^{−t} ymGenusSO3 g t`.

Joins: Hartnoll–Yang's SO(3) torus (`RH.YangMillsTheta.ymTorusSO3`, `heatTraceSO3`, `mellin_heatTraceSO3`, in
`Vendor/Whole/Dec22/HartnollAdelic/SO3Torus.lean`, torus only) with Seth's lattice torus (`torusZ_div_hasSum`), the continuum
limits (`tendsto_torus`, `tendsto_torus_twisted`, `tendsto_hecke_torus`), and the glued surfaces of every genus (`genusZ`,
`genusZ_hasSum`, `tendsto_genus`, `tendsto_genus_twisted`, `mellin_ymGenus`). Their torus is the limit of a lattice integral,
and in genus `g` the even spins give `ζ(2s+2g−2)` with the odd-`n` factor `1 − 2^{−(2s+2g−2)}`; at `g = 1` this is
`mellin_heatTraceSO3`. The checker's remark stands: as physics, "SO(3)" carries a convention-dependent factor `2^{2g−2}` (the
group volume); the Lean defines the average and is correct as stated.

## Restate.lean (Y2-26): one object under four names, and the genus-`g` chain to ζ

- `genusHeat_one : genusHeat 1 = heatTrace`, `genusHeatTwisted_one : genusHeatTwisted 1 = heatTraceTwisted`,
  `genusXi_one s : genusXi 1 s = Γ(s) ζ(2s)`.
- `squareLattice_eq t N : squareLattice t N = RH.MigdalJoin.latticeZ ((N+1)²/(2t)) (N+1) (N+1)`.
- `heckeSquare_eq q N : heckeSquare q N = latticeZ (matchedCoupling q) (N+1) (N+1)`.
- `cylConnGram_eq'`: `YMCentre.Toy2D.cylConnGram_eq` with `H := openSU2CharacterStatements`:
  `cylConnGram L β n a t = ∑_{j ∈ a.support.erase 0} a_j² cHat β (2j)^{L t}` for `β > 0`, `t ≤ n`.
- `genusLattice g t N := genusZ ((N+1)/(2t)) g N 0 / Zβ(..)^{N+1}`; `genusLatticeSO3` its flux average.
- `tendsto_coupling`, `area_const`: the coupling `(N+1)/(2t) → ∞` and the area `(N+1)/(2·(N+1)/(2t)) = t`.
- `tendsto_genusLattice g ht : Tendsto (genusLattice g t) atTop (𝓝 (ymGenus g t))`; `tendsto_genusLatticeSO3` to `ymGenusSO3 g t`.
- `lattice_genus_zeta g`: `∃ Z`, (a) `genusLattice g t → Z t` for every `t > 0`; (b) for `0 < Re s`, `3/2 < Re s + g`,
  `mellin (e^{−t} Z t) s = Γ(s) ζ(2s+2g−2)`; (c) every `Φ` differentiable on `genusDomain g` that equals that transform where it
  converges vanishes in `1 − g < Re s < 3/2 − g` only on `Re s = 5/4 − g` (`genus_zeros_on_line`, through `RH.riemann_hypothesis`).
- `lattice_genusSO3_zeta g`: `∃ Z`, `genusLatticeSO3 g t → Z t` and `mellin (e^{−t} Z t) s = (1 − 2^{−(2s+2g−2)}) Γ(s) ζ(2s+2g−2)`.

Joins: `GenusZeta` with `AreaTransform` at genus one; `LatticeZeta.squareLattice` and `HeckeLimit.heckeSquare` with
`MigdalJoin.latticeZ`; Seth's `CylinderCorr` with `Unconditional`; and `GenusGlue` + `GenusZeta` into the genus-`g` form of
`lattice_yangMills_zeta`.

## Not done here

- Nothing in the brief was left out.
- The filing lines in shared files were not written: `Vendor.lean` (`sh scripts/mk_roots.sh`), `scripts/viewer.py`
  (`AREA_OF_PREFIX` for `RH.TorusContinuum`), `scripts/intake_modules.tsv`, `dag/backlog.tsv` and the `dag/STATE.md` row. Those
  files are being changed by other sessions at the same time (uncommitted edits in the tree); the session that commits this
  wave adds them.
