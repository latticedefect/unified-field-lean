# billiard_bound: the energy bound on Hartnoll–Yang's table

Tom, 2026-12-21: "what would you need to prove quantum gravity", then "Build the bound", then "Prove they exist", then (on the Hecke eigenfunction) "Build it", then "Prove it symmetric".

Hartnoll–Yang (arXiv:2502.02661 eq. 4–6, read in `plans_2026-12-18/turok_cm_hartnoll_mp/HARTNOLL_READING.md`): near a
spacelike singularity Einstein's equations at one point of space are a particle on the table `0 ≤ x ≤ ½`, `x² + y² ≥ 1`.
The Wheeler–DeWitt wave solves `−y²Δψ = λψ`, `λ = s(1 − s)`, with `ψ = 0` on the three walls.

## Where the Lean went

`Vendor/Whole/Dec21/BilliardBound/`, namespace `RH.BilliardBound`, 393 theorems and 77 definitions and instances,
standard axioms (`Axioms.lean`, output `axioms.out`). Each module compiles in about 10 s at about 6.5 GB, most of it
imports.

| Module | Theorems | What it states |
|---|---|---|
| `Slice` | 5 | `f(a) = f(b) = 0` gives `(π/(b − a))² ∫|f|² ≤ ∫|f′|²` |
| `Table` | 26 | the table, its slices, Tonelli over the slices, the partial derivatives and their continuity |
| `EnergyBound` | 17 | `energy_bound`, `mass_bound`, `energy_bound_integral`, `energy_bound_three` |
| `Green` | 17 | `green_trunc`, `green` |
| `WaveDoor` | 7 | `eigenvalue_mul_norm`, `eigenvalue_ge`, `wave_on_half_line`, `odd_wave_on_half_line` |
| `ReflectionGroup` | 38 | the group `W` of the maps of `ℍ` induced by `GL₂(ℤ)`, its sign, and the table as its fundamental domain |
| `Fold` | 18 | the odd automorphic extension, folding, Schur's bound on the tile |
| `Kernel`, `KernelCalculus` | 20, 18 | the point-pair kernel `hb(uu z w)`, its gradient and its Laplacian |
| `Smoothing` | 22 | integral operators with smooth kernels: differentiation under the integral to every order |
| `Parts` | 5 | integration by parts on the half plane |
| `Operator` | 34 | the smoothing operator on `L²(tile)`: bounded, symmetric, values smooth, odd and zero on the walls |
| `Gradient`, `Compact` | 3, 17 | energy and cusp bounds; the squared operator is compact |
| `Laplace` | 11 | the Laplacian commutes with the smoothing operator |
| `Existence` | 17 | `eigen_of_vector`, `wave_of_eigen`, `exists_eigenfunction`, `exists_wave` |
| `HeckeCount` | 15 | the maps `(az + b)/d`; an image of the tile meets at most `n⁴` copies of it (`lintegral_comp_le`) |
| `Hecke` | 23 | `T_p` on functions: keeps odd functions odd (`heckeOp_odd`); `T_p T_q = T_{pq}` (`heckeOp_heckeOp`) |
| `HeckeOperator` | 20 | `T_p` on `L²(tile)`, commuting with the smoothing operator, the Laplacian and `T_q` |
| `HeckeWave` | 4 | `exists_common_eigenvector`, `exists_hecke_wave` (with `λ_p` real) |
| `HeckeCoset` | 28 | the coset matrices `rmat p k`; every integer matrix of determinant `±p` is `B · rmat p k` (`hnf_exists`), uniquely (`hnf_unique`); integer matrices acting on `ℍ`, the adjugate as inverse (`nact_adj`) |
| `HeckeReindex` | 14 | at a point, the pairs `(k, g)` with `α_k⁻¹ g u` in the tile are the cosets (`coset_sum`) |
| `HeckeSymm` | 14 | `T_p` symmetric: `heckeOp_symm`, `Hop_symm`, `Hop_isSymmetric` |

## The result

- **The bound.** For every `C¹` function on the upper half plane that vanishes on the walls,
  `4π² ∫ |ψ|² dx dy/y² ≤ ∫ |ψ_x|² dx dy` over the table (`energy_bound`, in `[0, ∞]`, no integrability assumed).
  - The proposal was `3π²`, from "every slice has width at most ½ and `y ≥ √3/2`". The slice at height `y` has width at
    most `y/2` (`width_le`), which gives `4π²`. `3π²` is `energy_bound_three`.
- **The door** (`wave_on_half_line`, on `RH.SelbergHalf.selberg_iff`). A nonzero finite-energy `C²` wave of eigenvalue
  `s(1 − s)` has `Re s = ½`, `Im s ≠ 0` and `(Im s)² ≥ 4π² − ¼`. `λ` is any complex number at the start: its reality
  comes from Green's identity.
- **Odd automorphic waves** (`odd_wave_on_half_line`). The walls come from `RH.HartnollTurok.odd_automorphic_walls`. This
  is Selberg's bound for the odd level-one waves of finite energy, which `HARTNOLL_READING.md` had as cited.

## How the proof goes

1. One slice. For `k < π/(b − a)`, `(f′ + k tan(k(x − m)) f)² = f′² − k²f² + (k tan(k(x − m)) f²)′`. Integrate, then let
   `k → π/(b − a)`. The tangent stays finite on the closed interval, so nothing is singular at the ends.
2. Green's identity without a divergence theorem. The `x` part is integrated along horizontal slices and the `y` part
   along vertical ones. Every slice ends on a wall, except at the cut `y = Y`.
3. The cusp. The flux through height `Y` has a limit as `Y → ∞` and is integrable in `Y`, so the limit is `0`. No decay
   is assumed.

## Existence (Tom: "Prove they exist")

`exists_wave`: there is a nonzero smooth `ψ` on the upper half plane, invariant under `SL₂(ℤ)` and odd under `z ↦ −z̄`,
zero on the three walls and of finite energy on the table, with `−y²Δψ = s(1 − s)ψ` on all of `ℍ`, `Re s = ½` and
`(Im s)² ≥ 4π² − ¼`. That is an odd Maass form of level one. The proof:
1. **Fold.** The table is a fundamental domain of the maps of `ℍ` induced by `GL₂(ℤ)` (`isFundamentalDomain_tile`). A
   square-integrable `f` on it extends to an odd automorphic function `E f`.
2. **Smooth.** `K f = ∫ E f(w) hb(uu z w) dμ(w)`, with `hb` a smooth cut-off and `uu = |z − w|²/(Im z Im w)`. It is bounded
   (`schur`), symmetric (`Kop_symm`, by folding), and `K f` is smooth, odd, zero on the walls and of finite energy.
3. **Compact.** `K²` below height `Y` is an integral of rank-one operators (`compact_gram`). Above `Y` its norm is at most
   `(C/Y)²` (`tail_sq`): `K f` vanishes on the walls, so the slice inequality `mass_bound` bounds it by its energy.
4. **Eigenspace.** `K ≠ 0`, so `K²` has a nonzero eigenvalue `μ` with a finite-dimensional eigenspace (Mathlib's spectral
   theorem). The Laplacian commutes with `K` (`Lh_comm`: the kernel has the same Laplacian in either variable, and
   integration by parts), so it acts on that eigenspace and has an eigenvector there.
5. **The door.** The eigenvector is a wave, and `wave_on_half_line` puts it on `Re s = ½`.

The rank-one integral in step 3 is the idea of a private lemma in OpenAI's `RankCircuits/LT/Kernel/Gram.lean` (read in
`Ports/OpenaiErh`), proved again here on `ℍ`.

## The Hecke wave (Tom: "Build it")

`exists_hecke_wave`: the wave can be taken with numbers `λ_p` such that, for every prime `p`,
`ψ(pz) + ∑_{j<p} ψ((z + j)/p) = λ_p ψ(z)`, and for distinct primes `p`, `q`,
`∑_{ad = pq, 0 ≤ b < d} ψ((az + b)/d) = λ_p λ_q ψ(z)`. The operator is unnormalised: the usual `T_p` is `p^{−1/2}` times it.
1. **`T_p` on functions** (`Hecke`). It is `RH.HeckeTau.heckeT` in weight 0; its `S` law is that module's argument
   (`up_S`, `down0_S`, `gam_smul`), and `z ↦ −z̄` turns the shift `j` into `−j`. So `T_p` keeps odd automorphic
   functions odd (`heckeOp_odd`). For distinct primes both `T_p T_q` and `T_q T_p` reduce, by shifts of period one, to
   the same `p + q + pq + 1` maps (`heckeOp_heckeOp`), so they commute.
2. **Bounded on the table** (`HeckeCount`). `∫_tile G(αz) dμ ≤ n⁴ ∫_tile G dμ` for `α` an integer matrix of determinant
   `n` and `G ≥ 0` invariant: two elements of the group that put `α⁻¹ g⁻¹ x` in the tile and agree mod `n` differ by
   `B ≡ 1` mod `n`, and `α⁻¹ B α` is then integral and moves a point of the tile into the tile, so `B = ±1`. The bound
   `n⁴` is crude (the sharp count is `p + 1`) and enough.
3. **Commuting** (`HeckeOperator`). A point-pair kernel commutes with `T_p`: substitute `w ↦ (aw + b)/d`, which keeps the
   area and `uu`. So `T_p` commutes with the smoothing operator and the Laplacian, and so it acts on the eigenspace of
   `exists_wave`'s proof.
4. **Common eigenvector** (`HeckeWave`). Commuting operators on a nonzero finite-dimensional space have one: a nonzero
   invariant subspace of least dimension is inside every eigenspace it meets. `Existence` was split into
   `eigen_of_vector` and `wave_of_eigen` so the same last steps serve both theorems.

## `T_p` is symmetric (Tom: "Prove it symmetric")

`heckeOp_symm`: `∫_tile (T_p F) Ḡ dμ = ∫_tile F (T_p G)‾ dμ` for odd `F`, `G` square-integrable on the tile; so `T_p` is a
symmetric operator on `L²(tile)` (`Hop_isSymmetric`) and the `λ_p` of `exists_hecke_wave` are real.
1. **One coset at a time** (`setIntegral_eq_psiK`). `∫_tile F(α_k z) Ḡ(z)` with `w = α_k z` is an integral over `ℍ` of
   `F(w) Ḡ(α_k⁻¹ w)` on `α_k · tile`. Its absolute value is bounded by `lintegral_comp_le`, so it is integrable.
2. **Unfold** over the copies `g · tile` (Mathlib's `IsFundamentalDomain.integral_eq_tsum'`) and swap sum and integral
   (`integral_tsum`): the left side is `∫_tile F(u) ∑_k ∑_g χ(g) Ḡ(α_k⁻¹ g u)`, over the `g` with `α_k⁻¹ g u` in the tile.
3. **Reindex** at almost every `u` (`coset_sum`). Write `adj(α_k) A_g = B · α_{k'}` in normal form; then
   `α_k⁻¹ g u = B α_{k'} u`, `B` is the one element of `W` that moves `α_{k'} u` into the tile, and the signs `χ(g)`,
   `det B` cancel. Uniqueness of the normal form makes `(k, g) ↦ k'` injective; the normal form of `adj(A_h α_{k'})` makes
   it onto. So the double sum is `∑_{k'} Ḡ(α_{k'} u) = (T_p G)‾(u)`.
4. The normal form for determinant `p` is Mathlib's reduction of matrices of fixed determinant
   (`FixedDetMatrices.induction_on`); determinant `−p` goes through `z ↦ −z̄`.

No subgroup of finite index and no fundamental domain other than the tile was needed: the sum over the cosets is taken
pointwise, after unfolding.

## What it needs

- **How many waves.** Infinitely many pairwise orthogonal Hecke waves are proved
  (`RH.BilliardBound.exists_heckeWave_seq`, `Vendor/Whole/Dec22/HartnollAdelic/WaveCount.lean:372`; this folder proves one).
  Not proved: that their eigenvalues are distinct or unbounded, that they span `L²(tile)`, and Weyl's law.
- **The `L`-function.** The `λ_p` are real (`heckeOp_symm`). They are tied to the Fourier coefficients of `ψ` in
  `HartnollAdelic`: the expansion in Bessel functions (`Whittaker`, `BesselUnique`), `b p = λ_p/√p` with the Euler product
  on `Re w > 1` (`HeckeWave.euler_one`, `WaveLOne.lean:141`), the entire completion and the functional equation
  (`WaveLambda.lean`). `|λ_p| ≤ 2√p` is the Ramanujan–Petersson conjecture, open for Maass forms (from memory, the best
  bound is Kim–Sarnak's exponent `7/64`); it enters `WaveGlue.wave_adelic` as a hypothesis.
- `RH.SelbergHalf.hilbertPolya_half` asks for an operator from a space to itself; `wave_on_half_line` goes through
  `selberg_iff` instead.
- Not covered: even level-one waves (no wall at `x = 0`, `x = ½`), De Clerck–Hartnoll–Yang's table in `ℍ³`, any other level.
- It is one point of space near a singularity, not a quantisation of the whole metric.

## Quick test (as measured)

`scratch/rayleigh.py` (`sage -python`, Rayleigh–Ritz with 1, 9, 25 and 56 functions that vanish on the walls):
- lowest energy over norm `101.78, 91.198, 91.147, 91.1413`, all above `4π² = 39.478`. The last agrees with the first
  odd Maass eigenvalue `¼ + 9.5337²` (from memory).
- lowest `∫|ψ_x|²` over norm `69.45, 55.30, 51.94, 48.88`, falling and above `4π²`.
