# ym_cluster (2026-12-24): consumers of the 4D lattice gap: vacuum clustering, the one-sided Gram form, reflection positivity and torus clustering of slice observables

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

This unit built the five candidates of `intake/raw/plans_2026-12-23/stitch_review/briefs/ym_cluster.json` (Y1-04 fix,
Y2-24 keep, Y1-16 keep, Y1-18 keep, Y1-17 keep; `checker_missed_notes` was empty). The record said no theorem takes
`RH.TransferOperator.UniformGap` as an input (`dag/YM_MAP.md` 8.8). Now `uniformGap_cluster` and `uniformGap_iff_oneSided`
take it, and `torus_cluster` takes `RH.OneBox.SmallBox`.

## Where the Lean is

Namespace `RH.TransferCluster`, four modules in `Vendor/Whole/Dec24/TransferCluster/`:

- `Vendor.Whole.Dec24.TransferCluster.VacuumCluster` (imports `TransferOperator.KernelChain`, `TransferOperator.LatticeGap`)
- `Vendor.Whole.Dec24.TransferCluster.OneSided` (imports Seth's `YMCentre.Toy2D.Gap` and `VacuumCluster`)
- `Vendor.Whole.Dec24.TransferCluster.SlicePair` (imports `VacuumCluster`)
- `Vendor.Whole.Dec24.TransferCluster.TorusCluster` (imports `OneBox.OneBox` and `SlicePair`)

No file outside these folders was edited. None of these modules is in `Vendor.lean` yet. The imports do not touch `Ports/`.

## Theorems, read off the Lean

### Y1-16: vacuum clustering at the `HasRatio` level and on the lattice (`VacuumCluster`)

- `inner_pow_perp`, `norm_pow_perp_le`, `pow_apply_eigen`: for a symmetric `T` with `T Ω = λ Ω`, the power `T^n` keeps
  `Ω^⊥`, and on `Ω^⊥` it is at most `(r λ)^n` when `‖T f‖ ≤ r λ ‖f‖` there. Also `T^n Ω = λ^n Ω`.
- `inner_pow_sub_le`: `|⟪φ, T^n ψ⟫ - λ^n ⟪φ, Ω⟫⟪Ω, ψ⟫| ≤ (r λ)^n ‖φ‖ ‖ψ‖` from the data of `RH.TransferOperator.HasRatio`.
- `hasRatio_cluster` (the brief's `HasRatio.cluster`): the same divided by `λ^t`:
  `|⟪φ, T^t ψ⟫ / λ^t - ⟪φ, Ω⟫⟪Ω, ψ⟫| ≤ r^t ‖φ‖ ‖ψ‖`.
- `uniformGap_cluster`: from `UniformGap N β` there are `δ > 0` and `L₀` such that at every side `L ≥ L₀` there is a
  continuous top eigenfunction `ω` (`act ω = λ ω`, `∫ ω² = 1`), and for all continuous slice functions `a`, `b` and every
  `t`, `|chainZ t (a ω) (b ω) / λ^t - (∫ a ω²)(∫ b ω²)| ≤ e^{-δ t} ‖a‖ ‖b‖`. It joins `RH.TransferOperator.UniformGap`
  (`LatticeGap`) with `chainZ`, `chainZ_eq_inner`, `exists_continuous_eigen`, `cls` (`KernelChain`). It is the brief's
  statement unchanged.
- `norm_cls_mul_le`: `‖cls (a ω)‖ ≤ ‖a‖` when `∫ ω² = 1`.
- `iterate_smul_apply`, `gram_eq_chainZ` (Y1-04, second part): `⟪cls f, (λ⁻¹ transfer)^[t] (cls f)⟫ = chainZ t f f / λ^t`.
  This writes the Gram value of Seth's one-sided interface as a slab integral of the 4D transfer kernel. It is the
  checker's corrected statement.

### Y2-24 and Y1-04: the gap as one-sided Gram decay (`OneSided`)

- `hasRatio_of_oneSided`: let `T` be symmetric with `T Ω = λ Ω`, `λ > 0`, `‖Ω‖ = 1`. If `λ⁻¹ T` has
  `YMCentre.Toy2D.OneSidedGramDecay` at the rate `Δ` on a set `D ⊆ Ω^⊥` dense in `Ω^⊥`, then `HasRatio T (e^{-Δ})`. The
  proof is `YMCentre.Toy2D.discrete_gap_of_oneSided` at `n = 1`.
- `oneSided_of_hasRatio`: the converse. If `‖T f‖ ≤ e^{-Δ} λ ‖f‖` on `Ω^⊥`, then `λ⁻¹ T` has one-sided Gram decay at the
  rate `Δ` on all of `Ω^⊥`, with `K = ‖ψ‖²` and `T₁ = T₀`.
- `uniformGap_of_oneSided` (Y2-24, the brief's statement unchanged): fix one `Δ > 0`. If at every side `L ≥ L₀` there is a
  top eigenpair `(λ, Ω)` with `λ⁻¹ transfer` of one-sided Gram decay at the rate `Δ` on a dense `D ⊆ Ω^⊥`, then
  `UniformGap N β`. This is a door: it states the 4D open input in the interface Seth's 2D toy discharges
  (`YMCentre.Toy2D.toy2D_vacuum_gap`), so the two routes meet at `discrete_gap_of_oneSided`.
- `uniformGap_iff_oneSided` (Y1-04, the checker's corrected statement): `UniformGap N β` holds iff for one `Δ > 0` and
  every `L ≥ L₀` there is a top eigenpair with `λ⁻¹ transfer` of one-sided Gram decay on `{ψ | ⟪Ω, ψ⟫ = 0}`. The (←)
  direction is `uniformGap_of_oneSided`, so Y1-04 and Y2-24 share one door. As the checker said, the equivalence is
  close to a restatement on `D = Ω^⊥`, but it is not vacuous.
- `symm_smul`, `smul_eigen_one`: `c T` is symmetric, and `(λ⁻¹ T) Ω = Ω`.

Per the checker, `YMCentre.Toy2D` is never opened, since it also defines `sliceHaar` and `plaq`. Seth's names are written
in full.

### The insertion formula and Y1-18, reflection positivity (`SlicePair`)

- `memLp_mul`, `mulOp`, `mulOp_ae`, `norm_mulOp_le`, `mulOp_symm`, `mulOp_one`: multiplication by a continuous `A` on the
  real `L²(μ)` is a continuous linear map. It is symmetric, its norm is at most `‖A‖`, and `mulOp 1` is the identity.
  This piece was missing from the tree (no multiplication operator on `L2`), so it is written here.
- `leftMul`, `leftMul_apply`, `kerOp_leftMul`: the operator of the kernel `A(x) K(x, y)` is `mulOp A * kerOp K`.
- `iterV`, `pathV`, `continuous_pathV`, `integral_pathV`, `pathV_eq_prod`, `prod_cyclicV`, `cyclicV_eq`, `hasSum_traceV`,
  `iterV_const`, `kerOp_iterV_single`: `KernelTrace`'s `iter`/`path`/`cyclic_eq_iter`/`hasSum_trace` for a sequence of
  kernels `Ks 0, Ks 1, …`. The cyclic integral of the sequence is the diagonal integral of its composition, which is a
  trace over any countable Hilbert basis. A run of copies of `K` with one `B(x) K(x, y)` at the step `j` has the operator
  `T^j M_B T^{n+1-j}`.
- `insKer`, `prod_insKer`: `∏_τ insKer τ (u_τ, u_{τ+1}) = A(u_0) B(u_{τ₀}) ∏_τ K(u_τ, u_{τ+1})`.
- `inner_pow_comm`: a power of a symmetric operator is symmetric.
- `hasSum_cyclicPair_eigen`: take a continuous symmetric kernel `K`, a countable Hilbert basis of eigenvectors of its
  operator `T`, and `τ₀ = t > 0` in `Fin (n + 2)`. Then `∫ A(u_0) B(u_{τ₀}) ∏_τ K(u_τ, u_{τ+1}) = ∑_i λ_i^t ⟪B e_i,
  T^{n+2-t} A e_i⟫`.
- `integral_slices_mul`: `∫ F((slices U).2) e^{-S(U)} dU = ∫ F(u) ∏_t transferKernel(u_t, u_{t+1}) du` for continuous
  `F`. It is `RH.TransferOperator.partition_eq_cyclic` with a function of the slices inserted.
- `sliceObs A s U = A ((slices N L U).2 s)`: the brief's definition.
- `hasSum_slicePair_eigen`: for a countable Hilbert basis with `transfer e_i = λ_i e_i` and `0 < t < L`,
  `∫ A(U_0) B(U_t) e^{-S} dU = ∑_i λ_i^t ⟪B e_i, transfer^{L-t} A e_i⟫`. It joins `StatementsV3.wilsonAction` and
  `latticeHaar` with the spectrum of `RH.TransferOperator.transfer`. It is the insertion lemma of Y1-17's plan, step (i).
- `integral_cyclic_shift`: the weight of a cyclic chain is invariant under a time shift, by
  `measurePreserving_piCongrLeft`. Y1-18 used this instead of Y1-21's `wilsonExpectation_configShift`, which this unit
  does not have.
- `transfer_pow_nonneg`: `0 ≤ ⟪f, transfer^m f⟫` for `β ≥ 0`. For even `m` it is a square. For odd `m` it is
  `RH.TransferOperator.transfer_nonneg` at `T^k f`.
- `sliceObs_reflection_nonneg` (Y1-18): for `β ≥ 0`, every continuous slice observable `A` and every `s : ZMod L`,
  `0 ≤ wilsonExpectation N L β (fun U => sliceObs A (-s) U * sliceObs A s U)`. It joins
  `RH.TransferOperator.transfer_nonneg` and the eigenbasis of `hasSum_eigenvalues` with `StatementsV3.wilsonExpectation`.
  This is the tree's own lattice reflection positivity for time-reflected slice observables. It is more general than the
  brief: it has no `2 ≤ L` hypothesis, and `s` ranges over all of `ZMod L` instead of `t : ℕ` (the brief's form is the
  case `s = (t : ZMod L)`). When `2s = 0` the integrand is a square; otherwise it is `∑ λ_i^a ⟪A e_i, T^{L-a} A e_i⟫`
  with `a = (2s).val`.

### Y1-17: torus clustering from one small box (`TorusCluster`)

- `hasSum_swap_of_nonneg`: for a nonnegative double series whose column sums sum to `g`, the row sums also sum to `g`.
- `mul_le_add_pow`, `abs_mul_abs_le`: `a^t b^s ≤ a^{t+s} + b^{t+s}` for `a, b ≥ 0`, and
  `|x||y| ≤ (κ x² + y²/κ)/2` for `κ > 0`.
- `thermal_block`: take weights `μ_i ≥ 0` with `∑ μ_i^{t+s} = S` and symmetric `X`, `Y` of norms at most `α`, `β`. If
  `c_i = ∑_j μ_j^s ⟪Y e_i, e_j⟫⟪e_j, X e_i⟫`, then `∑_i μ_i^t c_i` converges to a `w` with `|w| ≤ 2 α β S`. This is the
  checker's thermal-block bound, using `a^t b^s ≤ a^L + b^L` in place of Young's inequality.
- `norm_le_of_eigenbasis`: on `(e i₀)^⊥`, an operator that is diagonal in `e` with every other eigenvalue `≤ r λ_{i₀}` is
  at most `r λ_{i₀}`.
- `connected_le`: the real-number algebra of the connected function. If `λ ≤ Z ≤ (1+ε) λ` and the three traces lie within
  the stated distances of `λ a b`, `λ a`, `λ b`, then `|N_{XY}/Z - (N_X/Z)(N_Y/Z)| ≤ 8 α β (ρ + ε)`.
- `spectral_cluster`: the abstract torus estimate. Take a symmetric `T` with a Hilbert basis of eigenvectors, `λ_i ≥ 0`, a
  top `λ₀ > 0` with every other `λ_i ≤ r λ₀`, `Z = ∑ λ_i^L` and `Z - λ₀^L ≤ ε λ₀^L`. Then
  `|N_{XY}/Z - (N_X/Z)(N_Y/Z)| ≤ 8 α β (r^t + r^{L-t} + ε)` for `0 < t < L`. The proof splits `N_{XY}` into the vacuum
  term, two mixed terms bounded by `inner_pow_sub_le` (the `HasRatio`-level lemma, used again here), and the thermal block.
- `purity_cube_bound`: `RH.OneBox.Box.purity_cube` with its period placed. The period `n = 2^(k+1) L₀` has `n ≤ L` and
  `L / (2L₀) < 2^(k+1)`. The checker found that `purity_cube` alone gives only `∃ k`, so this restatement copies its proof
  (`Box.whole`, `Box.scales`, `Box.between`) and adds the two bounds. `Doubling.lean` is not edited.
- `box_spectrum`: suppose `boxDefect N β L₀ ≤ u` with `0 < u < 1/80`. Then at every side `L ≥ 2L₀` the transfer operator
  has a countable Hilbert basis of eigenvectors with `λ_i ≥ 0` and `∑ λ_i^L = wilsonPartitionFunction`. It has a top
  `λ_{i₀} > 0` with every other `λ_i ≤ e^{-δ} λ_{i₀}`, `δ = -log(80u)/L₀`, and `Z - λ_{i₀}^L ≤ (80u)^(L/(2L₀)) λ_{i₀}^L`.
  The thermal bound comes from purity at the period `n`: `(1-v)(a+X)² ≤ a² + Y` and `Y ≤ (v/(1-v)) a X` give `X ≤ v a`.
  Then `λ_i ≤ λ_{i₀}` carries it from `n` up to `L ≥ n`.
- `abs_wilsonExpectation_le`, `abs_sliceObs_le`: `|⟨F⟩| ≤ sup |F|`, and `|A(U_s)| ≤ ‖A‖`.
- `torus_cluster` (Y1-17, the brief's statement unchanged): if `β ≥ 0` and `SmallBox N β`, there are `δ > 0`, `C`, `L₁` and
  `ε : ℕ → ℝ` with `ε → 0` such that for every `L ≥ L₁`, all continuous slice observables `A`, `B` and `0 ≤ t ≤ L`:
  `|⟨A(U_0) B(U_t)⟩ - ⟨A(U_0)⟩⟨B(U_0)⟩| ≤ C ‖A‖ ‖B‖ (e^{-δ t} + e^{-δ (L - t)} + ε_L)` in
  `StatementsV3.wilsonExpectation` on `(ℤ/L)⁴`. The proof takes `C = 8`, `L₁ = 2L₀`, `δ = -log(80u)/L₀` and
  `ε_L = (80u)^(L/(2L₀))`, for any `u` strictly between `max(boxDefect, 0)` and `1/80`. It joins `RH.OneBox`
  (`SmallBox`, `box_boxZ`, `boxZ_cube`, `boxZ_wilson`, `exists_top`, `Box.whole/scales/between`) with
  `RH.TransferOperator` (`slices`, `transfer`, `hasSum_eigenvalues`, `transfer_nonneg`) and `StatementsV3.wilsonExpectation`.
  The ends `t = 0` and `t = L` use only `|⟨·⟩| ≤ sup`. The elaborated statement was checked: the second exponent is
  `-δ * (↑L - ↑t)` in `ℝ`, and `sliceObs B (↑t)` casts `t` to `ZMod L`. The hypothesis is satisfiable: `SmallBox 2 0`
  follows from `RH.OneBox.smallBox_strong` (in `scratch/Statements.lean`).

## Not built

Nothing in the brief was left out, and no candidate turned out false or vacuous. These differ from the brief's text:

- Y1-18 is stated more generally than proposed (no `2 ≤ L`, `s : ZMod L`). Its translation step uses the new
  `integral_cyclic_shift` instead of Y1-21.
- The brief's `HasRatio.cluster` is named `hasRatio_cluster`, because `HasRatio` lives in `RH.TransferOperator`, not in this
  namespace.
- Y1-04 (←) and Y2-24 are one door (`uniformGap_of_oneSided`), built once.

## What is still open on these routes

- `UniformGap N β`, and `SmallBox N β` at large `β`, are the open inputs. These theorems consume them; they do not
  discharge them.
- `torus_cluster` compares `⟨A(U_0) B(U_t)⟩` with `⟨A(U_0)⟩⟨B(U_0)⟩`, as the brief states it. That `⟨B(U_t)⟩ = ⟨B(U_0)⟩` is
  true by time translation (`integral_cyclic_shift` gives it at the cyclic level), but it is not stated here as a lemma on
  `wilsonExpectation`.
- `uniformGap_cluster` is the vacuum (top-eigenfunction-dressed) correlation, not `wilsonExpectation`. The torus form is
  `torus_cluster`, under `SmallBox`.

## Memory and time

- Imports alone (`scratch/Imports.lean`: Seth's `Toy2D.Gap` with all of Mathlib, `KernelChain`, `LatticeGap`,
  `OneBox.OneBox`): peak 6010 MB, 12 s.
- Highest peak in any run: 6352 MB (`lake build …OneSided`, which loads Mathlib through Seth's `Gap`). `TorusCluster`
  peaks near 3.8 GB.
- `lake build` times: `VacuumCluster` 2.8 s, `OneSided` 3.3 s, `SlicePair` 2.3 s, `TorusCluster` 8.6 s. Each
  `lake env lean` iteration took under 10 s.

## How to check

`sh intake/raw/plans_2026-12-23/stitch_review/tools/admit.sh 12 12000 900 lake env lean intake/raw/plans_2026-12-24/ym_cluster/Axioms.lean`
prints one `#print axioms` line for each of the 52 theorems of the four modules. Every line in `axioms.out` reads
`[propext, Classical.choice, Quot.sound]`. The elaborated statements of the main theorems are in `scratch/statements.out`
(from `scratch/Statements.lean`).
