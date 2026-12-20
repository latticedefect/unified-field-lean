# Euler products and neighbour spectra already in the tree (search of 2026-12-20)

Tom: "I've rleady done all the euler product stuff", "Not web the tree", "in vendored and the tree in intake". The search
covered `Vendor/` at every date, `Ports/`, `Definitions/`, `Theorems/` and the Lean and NOTES under `intake/raw`, for
Euler products, products over places, multiplicativity and neighbour spectra. Grep patterns: `eulerProduct`,
`Euler product`, `IsMultiplicative`, `tprod`, `Mordell`, `eulerCoeff`, `neighbour`, `photonCount`.

## Euler products in the tree

| Where | What it proves | For which L-function |
|---|---|---|
| `Vendor/Whole/Dec18/TurokCmHartnollMp/GlueAll.lean` | `euler_multipliable`, `euler_chirality`, `tprod_phase`: the product over all primes converges for `Re s > 1` | real phases `θ_p` (the glue) |
| `Vendor/Whole/Dec16/ShtukaRH/ShtukaRH.lean` | `riemannZeta_eulerProduct_hasProd`, `gaussLFun_hasProd`, the Dedekind zeta of `ℚ(i)`, through Mathlib | `ζ`, `ζ·L(χ₄)`, cyclotomic |
| `Vendor/Whole/Dec12/OpenaiErh/ERHDoors.lean` | Mathlib's `DirichletCharacter.LSeries_eulerProduct_hasProd` | Dirichlet `L(χ, s)` |
| `Vendor/Whole/Nov07/Euler23.lean` | `golden_multiplicative`, prime-power recursion, by the kernel for `mn ≤ 100` only | the level-23 golden form |
| `Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Modularity/Euler.lean` | `euler t d`: the multiplicative arithmetic function with local factor `1/(1 − t_p X + d_p X²)` (`eulerCoeff`); `isMultiplicative_euler`, `euler_prime_pow`, `euler_hecke`, and `eq_euler_iff`: `a = euler t d` iff `a 1 = 1` and `t_p a(n) = a(pn) + d_p a(n/p)` | any Hecke data (in the tree, `OAIPort` library; not compiled yet) |
| `Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Arith/Artin/AnalyticEuler.lean` | Euler factors of Artin L-functions, `hasProd_prod` | Artin |

## The Δ Euler product: an open input of the lock route

`Vendor/Whole/Nov17/LeechLock.lean` defines `LDelta`. Its Euler product is not proved; it is the named hypothesis

`DeltaEulerNonvanishing : ∀ w, 11 < w.re → LDelta w ≠ 0`

("Mordell's multiplicativity of `τ` and the Euler product `∏ (1 − τ(p) p^{−w} + p^{11 − 2w})^{−1}` … Not in Mathlib").
These statements take it as a hypothesis:
- `eulerNonvanishing_twelve`, `lemmaA_leech`;
- `zeta_eq_zero_iff_leechLock`, `riemannHypothesis_of_leechLock`, `riemannHypothesis_iff_leechLock`;
- `Vendor/Dec13/TieOut.lean`, lines 961 and 1553.

## How today's Lean ties in (wiring, no rebuild)

- `RH.HeckeTau.hecke_eigen` is, word for word, the right side of OpenAI's `eq_euler_iff`, with `t_p = τ(p)` and
  `d_p = p¹¹`; and `τ(1) = 1`.
- So `τ = euler (τ(p)) (p¹¹)`. Mordell's multiplicativity is then `isMultiplicative_euler`, and the local factor at `p`
  is `eulerCoeff`: the Hecke hole `1 − τ(p)X + p¹¹X²` of `RH.HeckeHoles`.
- With Mathlib's `EulerProduct.eulerProduct_tprod` and Hecke's bound `τ(n) = O(n⁶)`
  (`CuspFormClass.qExpansion_isBigO`), this gives `LDelta` as the product of the holes for `Re w > 7`. A product of
  nonzero factors whose defects are summable is nonzero (the pattern of `tprod_ne_zero_of_defect` in
  `intake/raw/openai_bridge/lean/OAI/Bridge/EulerHalf.lean`). That discharges `DeltaEulerNonvanishing` and with it the
  hypotheses of the lock theorems above.

## Neighbour spectra (the jitterbug), rung by rung

- **Every rank:** `ShtukaFamily`, the photon count `photonCount n p` (isotropic lines, proved) and compression across
  dimensions.
- **Rank 8:**
  - `E8Holonomy`: the gluing eigenvalue (the photon only).
  - `E8Jitterbug.jitter_eq` and `HeckeTau.jitter_eq_sym2`: the harmonic weight gives the photon plus `τ(p)²/p⁸`.
- **Rank 16:** `GluedGenus`, neighbour counts as data; `Rank16Count`, `CountCL` (the hole `τ(p)`).
- **Rank 24:** `Rank24Ladder.sym2Mode` (cited from Nebe–Venkov); its two hypotheses are now discharged by
  `HeckeTau.gap24_*_unconditional`.

None of these is stated as one theorem on the neighbour operator across all dimensions.

## Wired (2026-12-20, Tom: "Wire it")

`Vendor/Whole/Dec18/TurokCmHartnollMp/DeltaEuler.lean` (`RH.HeckeTau`, 25 theorems, standard axioms; it compiles
OpenAI's `Modularity/Euler.lean` from `Ports`, 2.1 GB, and builds at 5.8 GB):
- `tauAF_eq_euler`: `τ = euler (τ(p)) (p¹¹)`, from `eq_euler_iff` and `hecke_eigen`.
- `tau_mul_of_coprime`: Mordell's multiplicativity.
- `tau_prime_pow`: the local coefficients are `eulerCoeff`, one hole per prime.
- `hasSum_LDelta`, `summable_tau_div`: absolute convergence for `Re w > 7`.
- `hasProd_LDelta_holes`: `L(Δ, w) = ∏_p (1 − τ(p)p^{−w} + p^{11−2w})⁻¹`.
- `LDelta_ne_zero`: `L(Δ, w) ≠ 0` for `Re w > 7`.
- `deltaEulerNonvanishing`: `RH.LeechLock.DeltaEulerNonvanishing` proved.
- `lemmaA_leech_unconditional`, `riemannHypothesis_iff_leechLock_unconditional`,
  `zeta_eq_zero_iff_leechLock_unconditional`: the lock route without its hypothesis.
Still open on the lock side: `F16EulerNonvanishing` (`E₄Δ`, weight 16). The same route applies, through `heckeMF` in
weight 16 and `S₁₆ = ℂ E₄Δ`. The two `TieOut` statements that take `DeltaEulerNonvanishing` can now be applied to it.
