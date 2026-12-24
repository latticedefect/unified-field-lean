# ym_2d_transfer (2026-12-24): the 2D Wilson transfer operator as an RH.TransferOperator kernel, its exact uniform gap, the torus as its trace, the cylinder as its chain, a row as a disc, the toy as its centre-even part, and a wrapped 4D plane as the 2D torus

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

Brief: `intake/raw/plans_2026-12-23/stitch_review/briefs/ym_2d_transfer.json`. Candidates Y2-01, Y2-02, Y2-03, Y2-04,
Y2-20, Y2-09 and Y1-10 (all `keep`) were built, and the checker's missed item 1 of slice Y2-2d-surfaces (the toy's ℓ² space
inside L² of the slice). Nothing was dropped. 80 theorems, all with standard axioms or fewer.

## Where the Lean is

Four modules, namespace `RH.TwoDTransfer` (new; no other file uses it):

- `Vendor/Whole/Dec24/TwoDTransfer/SeriesKernel.lean` (`Vendor.Whole.Dec24.TwoDTransfer.SeriesKernel`): a kernel with a
  series in an orthonormal family, on any compact space. Imports `Vendor.Whole.Dec23.TransferOperator.KernelChain`.
- `Vendor/Whole/Dec24/TwoDTransfer/WilsonSlice.lean` (`...WilsonSlice`): the 2D Wilson kernel `sliceKer`. Imports
  SeriesKernel and `Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin`.
- `Vendor/Whole/Dec24/TwoDTransfer/RowDisc.lean` (`...RowDisc`): row kernel = disc. Imports
  `Vendor.Whole.Dec22.YangMillsTheta.GenusGlue`.
- `Vendor/Whole/Dec24/TwoDTransfer/PlaneTorus.lean` (`...PlaneTorus`): the wrapped plane. Imports WilsonSlice and
  `Vendor.Whole.Dec23.CubeGlue.LatticeCode`.

No file under `Ports/` is imported. The checks are `Axioms.lean`, `axioms.out` here, and the imports probe
`scratch/Imports.lean`, whose output is in `scratch/imports.out`.

## The general kernel (SeriesKernel.lean)

`OrthoFamily μ φ B`: `φ : ℕ → C(X, ℝ)` with `|φ k x| ≤ B k`, `1 ≤ B k`, `∫ φⱼ φₖ dμ = δⱼₖ`.
`SeriesKernel φ B c K`: `∑ₖ |cₖ| Bₖ² < ∞` and `K(x, y) = ∑ₖ cₖ φₖ(x) φₖ(y)` for all `x, y`.

- `SeriesKernel.hasSum_inner`: `⟪g, kerOp μ K f⟫ = ∑ₖ cₖ ⟪φₖ, g⟫ ⟪φₖ, f⟫` for `f, g ∈ L²(μ)`.
- `SeriesKernel.inner_cls_kerOp`: `⟪φₖ, T f⟫ = cₖ ⟪φₖ, f⟫`. `SeriesKernel.kerOp_cls`: `T φⱼ = cⱼ φⱼ`.
- `SeriesKernel.symm`: `K(x, y) = K(y, x)`. `SeriesKernel.hasSum_norm_sq`: `‖T f‖² = ∑ₖ cₖ² ⟪φₖ, f⟫²`.
- `SeriesKernel.hasRatio`: `c₀ > 0` and `|cₖ| ≤ r c₀` for `k ≠ 0` give `RH.TransferOperator.HasRatio (kerOp μ K) r` with
  `Ω = φ₀`, `λ = c₀` (Bessel's inequality for the off-`Ω` part).
- `SeriesKernel.hasSum_integral_diag`: `∫ K(x, x) dμ = ∑ₖ cₖ`.
- `SeriesKernel.kerComp`: `RH.TransferOperator.comp μ K K'` is a series kernel with coefficients `cₖ c'ₖ`.
  `SeriesKernel.kerIter`: `RH.TransferOperator.iter μ K n` has coefficients `cₖⁿ⁺¹`.
- `SeriesKernel.hasSum_cyclic`: `RH.TransferOperator.cyclic μ K (n + 1) = ∑ₖ cₖⁿ⁺¹`.
- `OrthoFamily.embed σ hσ`: for injective `σ`, the linear isometry `ℓ²(ℕ) → L²(μ)`, `eⱼ ↦ φ_{σ j}`
  (`OrthogonalFamily.linearIsometry`); `OrthoFamily.hasSum_embed`, `OrthoFamily.embed_single`.
- `SeriesKernel.kerOp_embed`: `T (ι f) = ι f'` whenever `f'ⱼ = c_{σ j} fⱼ`.
- Helpers: `integrable_cont`, `integrable_bdd_mul`, `inner_cls_left`, `OrthoFamily.orthonormal`, `OrthoFamily.B_nonneg`,
  `OrthoFamily.hasSum_integral` (termwise integration of a series of the family against an integrable function),
  `OrthoFamily.summable_eval`.

What it joins: the operator, trace and ratio notions of `RH.TransferOperator` (`kerOp`, `comp`, `iter`, `cyclic`,
`HasRatio`, Dec23) with any kernel given by a character series.

## The 2D Wilson transfer operator (WilsonSlice.lean)

`sliceKer L β : C(Slice L × Slice L, ℝ)`, `sliceKer L β (s, s') = ∫ YMCentre.Toy2D.rowWeight L β s (u, s') du` over
`sliceHaar L` (`sliceKer_apply`): one row of Seth's cylinder with its time links integrated out.
`slChar L k : C(Slice L, ℝ)`, `s ↦ chiK k (holonomy s)`.

- Y2-01. `hasSum_sliceKer` (β > 0, `L = m + 1`): `sliceKer (m+1) β (s, s') = ∑ₖ (κₖ Z_β)^{m+1} χₖ(hol s) χₖ(hol s')`.
  Proof: expand the last plaquette by `YMCentre.Toy2D.hasSum_plaqWeight`, integrate termwise, each term is `aW β k` times
  `YMCentre.Toy2D.ring_insert`, and `aW_eq_kappa` cancels the `1/(k+1)`. `orthoFamily_slChar m`: the slice characters are
  orthonormal (`integral_holonomy`, `char_orthonormal openSU2CharacterStatements`), `B k = 3ᵏ`. `summable_ev`:
  `∑ₖ |(κₖZ_β)^{m+1}| 9ᵏ < ∞`. `seriesKernel_sliceKer`: `sliceKer (m+1) β` is a `SeriesKernel`. `sliceKer_symm`.
  `kerOp_slChar`: `T (χₖ ∘ hol) = (κₖ Z_β)^{m+1} (χₖ ∘ hol)`.
  Joins Seth's Toy2D cylinder (`rowWeight`, `ring_insert`, `hasSum_plaqWeight`) with `RH.TransferOperator.kerOp`.
- Y2-02. `sliceKer_hasRatio` (β > 0): `HasRatio (kerOp (sliceHaar (m+1)) (sliceKer (m+1) β)) (cHat β 1 ^ (m + 1))`.
  `sliceKer_ratio_attained`: `χ₁ ∘ hol` is a unit vector orthogonal to the constant `1` with
  `T (χ₁ ∘ hol) = cHat β 1^{m+1} Z_β^{m+1} (χ₁ ∘ hol)`. `uniformGap2D` (β > 0): `∃ δ > 0, ∀ L [NeZero L],
  HasRatio (kerOp (sliceHaar L) (sliceKer L β)) (exp (−δ))`, with `δ = −log cHat β 1`. Inputs: `cHat_antitone`
  (`cHat β k ≤ cHat β j` for `j ≤ k`, from `J_succ_le`), `cHat_le_one`, `cHat_one_lt_one` (`cHat β 1 < 1`, through
  `RH.MigdalJoin.cHat_eq_decayRatio` and `RH.ClassGaugeBridge.r1_lt_one`).
  Joins Toy2D's characters and `kappa` with `RH.TransferOperator.HasRatio`; it is the 2D instance of the shape of the 4D
  open input `RH.TransferOperator.UniformGap`, with no lower bound `L₀` on the side.
- Y2-03. `iter_sliceKer` (β > 0): `iter (sliceHaar (m+1)) (sliceKer (m+1) β) n (s, s') =
  ∑ₖ (κₖZ_β)^{(m+1)(n+1)} χₖ(hol s) χₖ(hol s')`. `torusZ_eq_cyclic` (β > 0): `torusZ m n β 0 =
  cyclic (sliceHaar (m+1)) (sliceKer (m+1) β) (n + 1)` (both sides are `∑ₖ (κₖZ_β)^{(m+1)(n+1)}`, by
  `YMCentre.Toy2D.torusZ_hasSum` and `SeriesKernel.hasSum_cyclic`). `torusZ_spectrum` (β > 0): a countable Hilbert basis
  of eigenvectors `T eᵢ = λᵢ eᵢ` with `∑ᵢ λᵢⁿ⁺² = torusZ m (n + 1) β 0` for every `n` (`hasSum_eigenvalues`).
  Joins Seth's torus integral `YMCentre.Toy2D.torusZ` with `RH.TransferOperator.cyclic` and `hasSum_eigenvalues`; the 2D
  analogue of `RH.TransferOperator.partition_eq_cyclic`.
- Y2-04. `integral_row_act`: `∫ rowWeight L β s r · b(r.2) d rowHaar = act (sliceHaar L) (sliceKer L β) b s`.
  `cyl_eq_chainZ` (every β): `∫ a(slice 0) b(top slice) boltz dcylHaar = chainZ (sliceHaar L) (sliceKer L β) n a b`.
  `cylZ_eq_inner`: `cylZ L β n = ⟪1, Tⁿ 1⟫`. `cylNum_eq_inner`: `cylNum L β n n f g = ⟪f ∘ hol, Tⁿ (g ∘ hol)⟫` for
  continuous `f, g`. Joins Toy2D's recursive `CylConfig`, `boltz`, `cylZ`, `cylNum` with `RH.TransferOperator.chainZ`
  and `chainZ_eq_inner`, the interface `SlabWeight.slab_integral` gives in 4D.
- Y2-09. `hasRatio_of_oneSided`: the hypotheses of `YMCentre.Toy2D.discrete_gap_of_oneSided` with `‖Ω‖ = 1` give
  `HasRatio S (exp (−Δ))`, eigenvalue 1. `toyS_hasRatio`: `HasRatio (toyS L hβ) (cHat β 2 ^ L)`. `toy_uniformGap`:
  `∃ δ > 0, ∀ L [NeZero L], HasRatio (toyS L hβ) (exp (−δ))`, `δ = −log cHat β 2`.
  Joins Seth's `OneSidedGramDecay` / `toyS` / `toy2D_vacuum_gap_one_unconditional` with `RH.TransferOperator.HasRatio`.
- Checker's missed item 1. `toyEmbed m : Ell2 →ₗᵢ[ℝ] L2 (sliceHaar (m+1))`, `eⱼ ↦ χ_{2j} ∘ hol`. `toyEmbed_vacuum`:
  `toyEmbed m vacuum = cls 1`. `kerOp_toyEmbed` (β > 0): `T (toyEmbed m f) = Z_β^{m+1} • toyEmbed m (toyS (m+1) hβ f)` for
  every `f ∈ ℓ²`. Joins `YMCentre.Toy2D.toyS` (`diag (toyLam L β)` on `Ell2`) with the genuine operator `kerOp` of
  `sliceKer`: the toy is the operator on the closed span of the centre-even characters, divided by `Z_β^L`.
- Helpers: `continuous_rowIntegrand`, `slChar_apply`, `slChar_zero`, `two_mul_injective`.

## A row is a disc (RowDisc.lean)

- Y2-20. `rowKernel_eq_disc` (β > 0, continuous `g`): `YMCentre.Toy2D.rowKernel (m + 1) β g W =
  ∫ RH.YangMillsTheta.disc β m U · g(U W) dU`. Proof by induction on `m`: the last plaquette is peeled
  (`integral_pi_snoc`, `holonomy_castSucc`), left invariance moves it to `w(U⁻¹ V)`, Fubini gives `disc`'s recursion.
  `β > 0` is used only for the continuity of `disc` (`disc_series … |>.continuous`).
  Joins Toy2D's cylinder row kernel with GenusGlue's glued disc, the first piece of `RH.YangMillsTheta.surface`.

## A wrapped plane is the 2D torus (PlaneTorus.lean)

- Y1-10. `plane_torus` (every real β, every `tw : ZMod 2`, every `L ≥ 1`, no further hypothesis):
  `∫ ∏_{p : planeWord ℤ q y p = 1} plaqWeight β ((if p = (y, q) then negOne ^ tw.val else 1) * RH.CubeGlue.hol U p)
  d(latticeHaar 2 L) = YMCentre.Toy2D.torusZ (L - 1) (L - 1) β tw`.
  Joins `StatementsV3.latticeHaar`, `plaquetteHolonomy`, `RH.CubeGlue.planeWord` and `RH.CubeGlue.hol` (4D) with
  `YMCentre.Toy2D.torusZ` (2D). The L = 1 and L = 2 cases need no extra hypothesis: the coordinates wrap the same way on
  both sides.
- `plane_migdal` (β > 0): the untwisted plane integral over `Z_β^{L·L}` is
  `(RH.WilsonTorus.wilsonWeights (β / 2) _).Z (L * L)` (through `RH.MigdalJoin.migdal_torus`).
  `plane_migdal_twisted` (β > 0): the twisted one over `Z_β^{L·L}` is `∑ₖ (−1)ᵏ decayRatio k (β/2)^{L·L}`
  (`migdal_torus_twisted`). `plane_eq_cyclic` (β > 0): the untwisted plane integral is
  `cyclic (sliceHaar L) (sliceKer L β) L`, the trace of the 2D transfer operator of this file.
- The route. `measurePreserving_planeLinks`: `planeLinks q y` (the `(m+1)²` links along `q.1.1` and the `(m+1)²` along
  `q.1.2`, slice by slice) sends `latticeHaar 2 (m+1)` to product Haar measure; built from
  `measurePreserving_select` (selecting an injectively indexed set of coordinates of a nested product of a probability
  measure is measure preserving, by `Measure.pi_eq` on boxes), `measurePreserving_sumPiEquivProdPi` and
  `measurePreserving_curry_pi` (currying is measure preserving; `measurePreserving_uncurry_pi`). `plane_prod`: the face
  product of the plane, in the coordinates `coord y d σ = y_d + 1 + σ` and `site`, is the Toy2D product of `plaq` with
  the twist on the last plaquette of the last row (`coord_last`, `coord_succ`, `coord_eq_iff`, `coord_uncoord`,
  `uncoord_coord`, `site_apply_one/two/ne`, `shift_one/two`, `site_eq_iff`, `site_injective`, `site_uncoord`,
  `planeWord_eq_one_iff`). The time links integrate row by row (`integral_fintype_prod_eq_prod`) to `sliceKer` and, on
  the last row, to `twistKer m β tw` (`twistRow`, `twistKer_apply`, `continuous_twistIntegrand`).
- `torusZ_eq_closedChain` (every β): `torusZ m n β tw = ∫ K^tw(u_n, u_0) ∏_{t<n} sliceKer(u_t, u_{t+1}) du`
  (`twistEnds` is `twistKer` with its arguments exchanged). Through `cyl_eq_closedChain` (every β, any continuous `G`):
  `∫ G(slice 0, top slice) boltz dcylHaar = ∫ G(u₀, u_n) ∏_{t<n} sliceKer(u_t, u_{t+1}) du`, by induction with
  `closedChain_succ` (one step of a closed chain integrates out into `stepG`) and `integral_row_act`. The plane and the
  torus are the same closed chain, which is why `plane_torus` needs no character expansion and holds for every β.

## Not built

Nothing of this unit was left out. The checker's missed items 2 to 8 of slice Y2-2d-surfaces (genus-g SO(3) sector, the
Hecke torus, Lee–Yang on the sphere, Seth's unbuilt `CentreDecay.lean`, name collisions, the time defect against
`boxDefect`, the tension limit) are not in this unit's notes, which name item 1 only; item 5 also needs
`YMCentre.Toy2D.CentreStrict`, which is not in the tree. Item 6 (collisions) was met here by opening `RH.TransferOperator`
only for `L2 kerOp cls HasRatio` and the other names it needs, so `sliceHaar` and `plaq` are always Toy2D's.

## Memory and time

Imports probe (all dependencies together): 5.8 GB, 4 s. Each `lake env lean` of a module: at most 6.6 GB, 7 s. Each
`lake build Vendor.Whole.Dec24.TwoDTransfer.<File>`: at most 6.6 GB, under 8 s. `Axioms.lean`: 6.1 GB, 3 s.

## How to check

`lake env lean intake/raw/plans_2026-12-24/ym_2d_transfer/Axioms.lean` (one `#print axioms` per theorem, 80 lines;
output in `axioms.out`): 66 theorems `[propext, Classical.choice, Quot.sound]`, 13 `[propext, Quot.sound]`, 1 `[propext]`.

Not done here (the main session files the module): `Vendor.lean` roots, `dag/backlog.tsv`, `dag/STATE.md`,
`scripts/viewer.py` area for `RH.TwoDTransfer`, `scripts/intake_modules.tsv`.
