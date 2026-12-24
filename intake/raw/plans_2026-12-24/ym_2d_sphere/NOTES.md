# ym_2d_sphere (2026-12-24): the SU(2) one-link transfer operator, the sphere as its trace, its exact gap from the sphere, the rotor chain on a cycle as the sphere, the flux sectors of the sphere and torus, and the quark of SU(2) as the spin-½ character

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

Brief: `intake/raw/plans_2026-12-23/stitch_review/briefs/ym_2d_sphere.json`. Candidates Y2-05, Y2-06, Y2-07, Y2-19,
Y2-21, Y2-22 (all `keep`) and Y1-14 (`fix`). Built: Y2-05, Y2-06, Y2-07, Y2-19, Y2-22 and the new parts of Y1-14. The
parts of Y2-21 and Y1-14 already proved elsewhere in the tree were not restated (see "Already in the tree"). 67 theorems,
all `[propext, Classical.choice, Quot.sound]`.

## Where the Lean is

Four modules, namespace `RH.OneLinkSphere` (new; no other file uses it):

- `Vendor/Whole/Dec24/OneLinkSphere/OneLink.lean` (`Vendor.Whole.Dec24.OneLinkSphere.OneLink`): the one-link kernel,
  the sphere as its trace, positivity, the gap, the power-sum lemma and the exact ratio. Imports
  `Vendor.Whole.Dec22.YangMillsTheta.GenusGlue`, `Vendor.Whole.Dec23.TransferOperator.LatticeGap`,
  `Vendor.Whole.Dec23.TransferOperator.KernelChain`, `Vendor.Whole.Dec24.TwoDTransfer.WilsonSlice`.
- `Vendor/Whole/Dec24/OneLinkSphere/RotorSphere.lean` (`...RotorSphere`): RotorLeeYang's SU(2) chain on `ℤ/T` is the
  sphere. Imports OneLink and `Vendor.Whole.Dec23.RotorLeeYang.SU2Rotor`.
- `Vendor/Whole/Dec24/OneLinkSphere/FluxSectors.lean` (`...FluxSectors`): `RH.OneBox.Twist` instances for the one-link and
  slice kernels. Imports OneLink and `Vendor.Whole.Dec23.OneBox.Flux`.
- `Vendor/Whole/Dec24/OneLinkSphere/QuarkLink.lean` (`...QuarkLink`): the quark of SU(2), the Wilson weight at N = 2, the
  twist as the colour centre and the box twist. Imports FluxSectors, RotorSphere and
  `Vendor.Whole.Dec24.ColourLattice.Centre`.

No file under `Ports/` is imported. Each module was compiled with `lake env lean` and built with
`lake build Vendor.Whole.Dec24.OneLinkSphere.<File>`; the four `.olean` files exist. The checks are `Axioms.lean` and
`axioms.out` here; `scratch/Imports.lean` and `scratch/imports.out` are the imports probe, `scratch/onelink.out` the last
`lake env lean` of OneLink.lean (clean).

## The one-link operator and the sphere (OneLink.lean)

Notation: `w_β = YMCentre.Toy2D.plaqWeight β`, `χₖ = YMCentre.Toy2D.chiK k`, `κₖ = kappa β k`, `Z_β = Zβ β`,
`T = RH.TransferOperator.kerOp (sunHaar 2) (linkKer β)` on the real `L²(SU(2), Haar)`.

- Y2-05. `linkKer β : C(SUN 2 × SUN 2, ℝ)`, `linkKer β (x, y) = w_β(x y⁻¹)` (`linkKer_apply`); `linkKer_symm`,
  `linkKer_mul_left` (invariant under `(x, y) ↦ (g x, g y)`), `plaqWeight_mul_comm`.
- `iter_linkKer` (every β): `RH.TransferOperator.iter (sunHaar 2) (linkKer β) n (x, y) = RH.YangMillsTheta.disc β n (x y⁻¹)`.
  Joins `RH.TransferOperator.iter` with GenusGlue's glued disc of `n + 1` plaquettes (Haar inversion and right
  translation turn the iterate step into `disc`'s recursion).
- `cyclic_linkKer` (every β): `RH.TransferOperator.cyclic (sunHaar 2) (linkKer β) (n + 1) = RH.YangMillsTheta.genusZ β 0 n 0`.
  Joins `RH.TransferOperator.cyclic` with the genus-0 closed surface of `n + 1` plaquettes.
- `act_linkKer_chiC` (every β): `RH.TransferOperator.act (sunHaar 2) (linkKer β) (chiC k) = (κₖ Z_β) • chiC k`, with
  `chiC k = ⟨χₖ, continuous_chiK k⟩`; `kerOp_linkKer_chiC`: `T (cls χₖ) = κₖ Z_β • cls χₖ`. Joins
  `YMCentre.Toy2D.step_eigen` with `RH.TransferOperator.kerOp`.
- `linkKer_eq_exp_gram` (β ≥ 0): `linkKer β (x, y) = exp(∑ⱼ gram β j x · gram β j y)`, `gram β j` the real and imaginary
  parts of the matrix entries times `√(β/2)` (`continuous_gram`, `abs_gram_le`: `|gram| ≤ √(β/2)`), from
  `RH.TransferOperator.re_trace_mul_inv`.
- `linkKer_nonneg` (β ≥ 0): `0 ≤ ⟪f, T f⟫` for all `f ∈ L²`, by `RH.TransferOperator.exp_form_nonneg`. `eigen_nonneg`: a
  unit eigenvector's eigenvalue is `≥ 0`.
- `linkKer_hasRatio` (β ≥ 0): `∃ r, 0 ≤ r ∧ r < 1 ∧ HasRatio T r`, by `RH.TransferOperator.exists_hasRatio` with the
  kernel's minimum on the compact space; the one-link analogue of `RH.TransferOperator.transfer_hasRatio`.
- `sphere_spectrum` (every β): `∃ ι (countable) e : HilbertBasis ι ℝ L², lam`, `T (e i) = lam i • e i` and
  `∀ n, HasSum (fun i => lam i ^ (n + 2)) (genusZ β 0 (n + 1) 0)`. Joins `RH.TransferOperator.hasSum_eigenvalues` with
  `cyclic_linkKer`.
- `genusZ_sphere_hasSum` (β > 0): `HasSum (fun k => (k + 1)² (κₖ Z_β)ⁿ⁺¹) (genusZ β 0 n 0)`, from
  `RH.YangMillsTheta.genusZ_hasSum` at `g = 0`, `tw = 0`.
- Y2-19. `card_eq_of_powerSum`: for `lam : ι → ℝ`, `mu : κ → ℝ` both `≥ 0`, if for every `T ≥ 2` some `S` has
  `HasSum (lam ^ T) S` and `HasSum (mu ^ T) S`, then `Nat.card {i // lam i = c} = Nat.card {k // mu k = c}` for every
  `c > 0`. Proof: the largest value `M` above `c` has the same multiplicity on both sides (`ncard_eq_of_top`, by
  `tendsto_powerSum`: `∑ (λᵢ/M)^(T+2) → #{λᵢ = M}` by dominated convergence), then those terms are set to `0`
  (`hasSum_zeroOut`) and induction on the number of terms above `c` (`ncard_eq_of_powerSum_aux`). Helpers:
  `finite_le_of_summable`, `hasSum_ite_const`, `tsum_div_pow`, `hasSum_sigma_fin`.
- `hasRatio_of_basis`: for a Hilbert basis of eigenvectors of a symmetric `T`, a unit `Ω` with `T Ω = λ Ω`, `λ > 0`, `λ`
  taken by one basis index `i₀` only, and `|evᵢ| ≤ r λ` for `i ≠ i₀`, `HasRatio T r` with this `Ω`. This settles the
  checker's proof gap (the `Ω` of `exists_hasRatio` is not shown to be the constant): here `Ω` is the constant function.
- `pwEigen β : (Σ k, Fin ((k + 1)²)) → ℝ`, `κₖ Z_β` repeated `(k + 1)²` times; `pwEigen_nonneg`, `pwEigen_hasSum`
  (its power sums are `genusZ β 0 (n + 1) 0`), `card_pwEigen_top` (`Z_β` is taken once), `pwEigen_ne` (no value in
  `(ĉ₁ Z_β, ∞)` other than `Z_β`), `kappa_lt_one` (`κₖ < 1` for `k ≥ 1`, through `RH.TwoDTransfer.cHat_antitone` and
  `cHat_one_lt_one`).
- `linkKer_hasRatio_exact` (β > 0): `HasRatio T (YMCentre.Toy2D.cHat β 1)`, with `Ω = cls χ₀` (the constant) and
  `λ = Z_β`. The eigenvalues of the basis of `sphere_spectrum` have the multiplicities of `pwEigen` by
  `card_eq_of_powerSum`, so the top value is simple and every other is `≤ ĉ₁ Z_β`. No completeness of the characters
  (Peter–Weyl) is used: the multiplicities are read off the sphere. Joins `sphere_spectrum` and
  `RH.YangMillsTheta.genusZ_hasSum` with `RH.TransferOperator.HasRatio`.

## The rotor chain on a cycle is the sphere (RotorSphere.lean)

- Y2-06. `cycleJ T β x y = if y = x + 1 ∨ x = y + 1 then β else 0` on `ZMod T`; `cycleJ_symm`, `cycleJ_nonneg`.
- `su2Pair_cycleJ` (`T ≥ 3`): `RH.RotorLeeYang.su2Pair (cycleJ T β) U = ∑ₜ β · halfReTr (U t (U (t+1))⁻¹)`, each bond
  once (`sum_cycleJ`: the neighbours `x + 1 ≠ x − 1`; `one_ne_zero_of_three_le`, `two_ne_zero_of_three_le`).
- `su2Z_cycle` (`T ≥ 3`, every β, every `E`): `RH.RotorLeeYang.su2Z (V := ZMod T) (cycleJ T β) (fun _ => 0) E =
  (genusZ β 0 (T − 1) 0 : ℂ)`. Joins RotorLeeYang's SU(2) spin chain (where `su2_leeYang` and `su2_decay` live) with
  GenusGlue's sphere, through `cyclic_linkKer`. The brief's `hβ : 0 < β` is not needed.
- `sphere_leeYang` (β ≥ 0, `c ≥ 0`): a zero `z` of `su2Z (cycleJ T β) (fun x => z c_x) E` has `Re z = 0`; it applies
  `RH.RotorLeeYang.su2_leeYang` to the sphere's coupling (the partition function at `z = 0` being the sphere).

## Flux sectors in 2D (FluxSectors.lean)

`RH.OneBox.Twist μ K` with `κ` the centre `−1 = YMIRBasin.ConcreteHaar.negOne` (the element `genusZ` and
`chiK_negOne_mul` use). Helpers: `negOne_mul_self`, `negOne_comm`, `negOne_inv_eq`.

- Y2-07. `linkTwist β : RH.OneBox.Twist (sunHaar 2) (linkKer β)`, `κ = MeasurableEquiv.mulLeft negOne`
  (`linkTwist_apply`).
- `linkTwist_tw` (every β): `(linkTwist β).tw (n + 1) = genusZ β 0 n 1`. Joins `RH.OneBox.Twist.tw` with the sphere with
  one unit of 't Hooft flux.
- `sphere_sec_eq` (every β, `s² = 1`): `(linkTwist β).sec s (n + 1) = (genusZ β 0 n 0 + s genusZ β 0 n 1) / 2`, by
  `RH.OneBox.Twist.sec_eq`, `RH.OneBox.trZ_eq_cyclic`, `cyclic_linkKer`.
- `sphere_sectors_spectral` (β ≥ 0, `s² = 1`): `RH.OneBox.Spectral ((linkTwist β).sec s)`, by
  `RH.OneBox.Twist.spectral_sec` with `linkKer_nonneg`.
- `genusZ_twisted_pos` (every β): `0 < genusZ β 0 n 1`, by `RH.OneBox.Twist.tw_pos`.
- `sphere_double_le` (β ≥ 0, `m ≥ 1`): `genusZ β 0 (2m + 1) 0 ≤ (genusZ β 0 m 0 + genusZ β 0 m 1)/2 · genusZ β 0 m 0`,
  `RH.OneBox.Twist.double_le` on the sphere.
- `lastFlip m i` (`−1` at `Fin.last m`, `1` elsewhere; `lastFlip_comm`, `lastFlip_mul_self`), `sliceFlip m` the
  measurable equivalence of slices (`continuous_flip`, `sliceFlip_apply`); `plaq_flip`: flipping the last link of both
  slices leaves every plaquette of the row unchanged; `sliceKer_flip`: the 2D Wilson kernel
  `RH.TwoDTransfer.sliceKer` is invariant.
- `sliceTwist m β : RH.OneBox.Twist (sliceHaar (m + 1)) (sliceKer (m + 1) β)`; `holonomy_flip`:
  `holonomy (sliceFlip m s) = negOne · holonomy s`; `seriesKernel_twistIter` (β > 0): the twisted iterate
  `Kⁿ⁺¹(s, κ s')` is a `RH.TwoDTransfer.SeriesKernel` with coefficients `(−1)ᵏ ((κₖ Z_β)^(m+1))^(n+1)`.
- `sliceTwist_tw` (β > 0): `(sliceTwist m β).tw (n + 1) = YMCentre.Toy2D.torusZ m n β 1`. Joins `RH.OneBox.Twist.tw`
  with Toy2D's 't Hooft-twisted torus.
- `torus_sec_eq` (β > 0, `s² = 1`): `(sliceTwist m β).sec s (n + 1) = (torusZ m n β 0 + s torusZ m n β 1) / 2`: at
  `s = 1` the no-flux sector, at `s = −1` the flux sector. Uses `RH.TwoDTransfer.torusZ_eq_cyclic`.
- `sliceKer_nonneg` (β > 0): `0 ≤ ⟪f, kerOp (sliceHaar (m+1)) (sliceKer (m+1) β) f⟫`, from the character series.
- `torus_sectors_spectral` (β > 0, `s² = 1`): `RH.OneBox.Spectral ((sliceTwist m β).sec s)`.

## The quark of SU(2) and the one centre (QuarkLink.lean)

- Y2-22, Y1-14. `quark_two_char`: `(RH.ColourGlue.quark 2).char U = (chiK 1 U : ℂ)`. Joins `RH.ColourGlue`'s SU(N)
  colour fluxes with Toy2D's SU(2) characters (by `char_quark`, `two_halfReTr_mul_chiK_zero`,
  `YMIRBasin.ConcreteHaar.im_trace`).
- Y1-14. `quark_two_bar`: `(RH.ColourGlue.quark 2).bar.char U = (RH.ColourGlue.quark 2).char U` (by
  `RH.ColourGlue.Flux.char_bar`, `chiK_inv`).
- `act_linkKer_quark` (every β): `∫ (linkKer β (x, y) : ℂ) · (quark 2).char y dy = (κ₁ Z_β : ℂ) · (quark 2).char x`: the
  colour quark of SU(2) is the eigenfunction of the one-link operator whose eigenvalue sets the ratio `ĉ₁` of
  `linkKer_hasRatio_exact`. Joins `RH.ColourGlue.quark` with `act_linkKer_chiC`.
- Y1-14. `exp_neg_plaq_two`: `Real.exp (−(β · RH.TransferOperator.plaq 2 g)) = Real.exp (−β) · plaqWeight β g`, from
  `RH.RotorLeeYang.plaq_eq`. Joins the 4D Wilson weight of `RH.TransferOperator` with the 2D weight of the one-link kernel.
- `linkTwist_centre`: `(linkTwist β).κ x = RH.ColourGlue.centre 2 · x`; `linkTwist_oneBox`:
  `(linkTwist β).κ x = RH.OneBox.negOne · x`. The twist of the sphere's flux sectors is the colour centre and the 4D
  box twist, through `RH.ColourLattice.concreteHaar_negOne_eq_centre` and `oneBox_negOne_eq_centre`.

## Already in the tree (not restated)

- Y2-21 `oneBox_negOne`, Y1-14 `negOne_eq`: `RH.CentreFlux.negOne_eq : RH.OneBox.negOne = YMIRBasin.ConcreteHaar.negOne`
  (`Vendor/Whole/Dec24/CentreFlux/FluxDuality.lean:354`).
- Y2-21 and Y1-14 `centre_two`: `RH.ColourLattice.oneBox_negOne_eq_centre` and `concreteHaar_negOne_eq_centre`, with
  `RH.ColourLattice.root_two : RH.ColourGlue.root 2 = −1` (`Vendor/Whole/Dec24/ColourLattice/Centre.lean:210–227`).
- Y1-14 `root_three`: `RH.ColourLattice.root_three : RH.ColourGlue.root 3 = RH.HeckeGauge.centreSU3`
  (`Vendor/Whole/Dec24/ColourLattice/Centre.lean:36`).
- Y1-14 `plaq_two`: `RH.RotorLeeYang.plaq_eq` (`Vendor/Whole/Dec23/RotorLeeYang/SU2Rotor.lean:246`), as the checker said.

They are in the modules of the ym_centre (`RH.CentreFlux`) and x_colour_lattice (`RH.ColourLattice`) units; a second
copy would be a second declaration of one statement. QuarkLink.lean uses the `RH.ColourLattice` ones.

## Not built

Nothing of the brief was dropped; the checker dropped no candidate and listed no missed items for this unit.

## Corrections made in this pass

FluxSectors.lean from the earlier pass did not compile: in `sliceKer_flip`, `congr 1` on the two integrals hit the
heartbeat limit; it is now `integral_congr_ae` and `Finset.prod_congr` with `plaq_flip`. `continuous_mul_left`
(deprecated) is `continuous_const_mul`.

## Memory and time

All runs under `intake/raw/plans_2026-12-23/alpoge_zeros_port/tools/sysguard.sh` (floor 5000 MB of available machine
memory), with other sessions' builds running. Lowest available memory seen: 9.2 GB. Each `lake env lean` of a module:
9–15 s. `lake build` of RotorSphere and FluxSectors: 20 s; of QuarkLink: 16 s. `Axioms.lean`: 11 s.

## How to check

`lake env lean intake/raw/plans_2026-12-24/ym_2d_sphere/Axioms.lean` (one `#print axioms` per theorem, 67 lines; output
in `axioms.out`): all 67 `[propext, Classical.choice, Quot.sound]`.

Not done here (the main session files the module): `Vendor.lean` roots, `dag/backlog.tsv`, `dag/STATE.md`,
`scripts/viewer.py` area for `RH.OneLinkSphere`, `scripts/intake_modules.tsv`.
