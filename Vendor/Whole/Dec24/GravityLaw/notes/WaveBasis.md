# WaveBasis: the Hecke waves are a complete set on Hartnoll–Yang's table

Module `Vendor.Whole.Dec24.GravityLaw.WaveBasis`, namespace `RH.GravityLaw.WaveBasis`, on `H = L²(tile)` of
`Vendor/Whole/Dec21/BilliardBound/Operator.lean`.

## Searched
`rg --no-ignore --hidden` over the folder. Lean: `HilbertBasis`, `dense.*eigen`, `HeckeWave`, `point-pair`, `selberg transform`,
`smoothing operator`, `HasCompactResolvent`, `diagonal operator`, `LinearPMap`. Notes, Sage, Python, TeX: `exists_heckeWave_seq`,
`completeness of the waves`, `waves span`, `HilbertBasis`, `point-pair`, `selberg transform`, `waves are complete`, `cusp forms? span`.
The matching files were read by their listing; the ones opened are those under "Reused" and `Evolution/Diagonal.lean`'s header.

## Reused (imported)
- `Vendor/Whole/Dec21/BilliardBound/`: the tile, `E`, `op`, `lapE_op`, `lapE_parts`, `schur`, `fold_integral`, `kernel_mass`,
  `mass_bound`, `green`, `compact_gram`-style compactness, `Hop`, `kernel_hecke`, `Hop_comm`, `Hop_symm`, `exists_common_eigenvector`.
- `Vendor/Whole/Dec22/HartnollAdelic/`: `HeckeWave` and its lemmas (`half`, `oddW`, `heckeOp_eq`, `lam_real`),
  `Pop_bump_linearIndependent` (L² of the tile is infinite-dimensional).
- `hypLap` (`Definitions/Def_RH_Triangle_Scattering.lean`), `lap` (`RH.SelbergHalf`).

`KernelCalculus.lean`, `Operator.lean` and `Compact.lean` of `BilliardBound` are stated for the one profile `hb`. A single
profile's operator may vanish on some wave, so `WaveBasis/{Kernel, Operator, Compact}.lean` restate them for every smooth
profile (`Prof`); most of those proofs are the originals with the profile as a parameter.

## The route
1. `Kernel`, `Operator`, `Compact`: for every profile `k`, `Kop k` is symmetric, commutes with every `Hop p`, and its square is
   compact. New: any two `Kop k`, `Kop k'` commute (`Kop_comm`); `exists_swap` gives a trace-zero matrix of positive determinant
   exchanging two points of the half plane.
2. `Family`: `kap t` has profile `−(4/t + u/t) h′(u/t) − h(u/t)`, `kt t` has `h(u/t)/t`. The `t`-derivative of `kap` is exactly the
   Laplacian of `kt`, and `0 ≤ kt ≤ kap`. So the mass of `kap t` is one number `M0 > 0` for all `t`, and on a wave with
   `y²Δψ = νψ` the eigenvalue of `Kop (kap t)` is within `|ν| M0 t` of `M0`. No volume estimate is used.
3. `Joint`: a closed nonzero subspace preserved by all the operators holds a common eigenvector (`exists_joint`); a common
   eigenvector is the class of a Hecke wave (`wave_of_joint`); the lower bound with compactness gives finiteness.
4. `Basis`: a maximal orthonormal set of common eigenvectors is a Hilbert basis.
5. `Diagonal`: `∑ λ_j c_j b_j` is self-adjoint and is the closure of any core. `Laplacian`: Green's identity makes `⟨f, hypLap f⟩`
   real, which gives the coefficients and the closure.

## Targets
| target | Lean | status |
|---|---|---|
| 1. the waves span | `waves_span` | proved, no hypothesis |
| 2. Hilbert basis of Hecke waves, with `s_j` and Hecke eigenvalues | `exists_waveBasis` (indexed by `ℕ`) | proved, no hypothesis |
| 3. finitely many `\|Im s_j\| ≤ T`, `\|Im s_j\| → ∞` | `finite_im_le`, `tendsto_im`, for every basis of Hecke waves; `waves_le_finiteDimensional` | proved, no hypothesis |
| 4. coefficients of `hypLap f` | `lap_coeff` | proved, no hypothesis |
| 4. expansion operator self-adjoint, closure of the Laplacian | `diagOp_isSelfAdjoint`, `closure_lapOpOdd`, `closure_lapOp`, `lapOp_essentially_selfAdjoint` | proved, no hypothesis |
| 5. every `Hop p` diagonal | `Hop_basis`, `Hop_coeff`, `Hop_hasSum` | proved, no hypothesis |

`wave_spectral_theorem` states 3, 4 and 5 together for any Hilbert basis `b` with `IsWaveBasis b ψ s lam`; `exists_waveBasis`
shows that hypothesis is met.

How target 4 is read: "smooth, odd" is `IsOddTableFn` (smooth on the half plane, `SL₂(ℤ)`-invariant, odd under `z ↦ −z̄`, finite
energy, `hypLap f` in `L²`); vanishing on the walls follows from it. `IsTableFn` drops the invariance and the oddness and asks
only that `f` vanish on the walls. The coefficients are proved for the larger class and the closure for both, with the same result.
Smooth means `C^n` on the open half plane for every `n`. `s_j(1 − s_j) = ¼ + (Im s_j)²` is `lap_eq`. No target was changed.

`Evolution/Diagonal.lean` (another module of this folder) has its own diagonal operator `gen b γ` on a Hilbert basis; `diagOp` here
was written separately and the two are not joined.

## Build
`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.WaveBasis`: `Build completed successfully (10941 jobs).` One warning in these files:
`Compact.lean:247:8`, `ContinuousLinearMap.sub_apply` deprecated.

## Axioms (`Axioms/WaveBasis.lean`)
```
'RH.GravityLaw.WaveBasis.waves_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.exists_waveBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.wave_spectral_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.lapOp_essentially_selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.lapOp_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.lapOpOdd_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.mem_diagOp_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.diagOp_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.lap_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.closure_lapOp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.closure_lapOpOdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.finite_im_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.tendsto_im' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.waves_le_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.Hop_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.Hop_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.Hop_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.Kop_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.Pop_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.eq_zero_of_Kop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.exists_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveBasis.joint_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Next step
Apply `exists_waveBasis` in `Evolution`: the waves `ψ_j` with frequencies `Im s_j` are the basis its unitary flow asks for, and its
generator squared is `lapOpOdd.closure − ¼`. The module is not yet in `Vendor.lean`.
