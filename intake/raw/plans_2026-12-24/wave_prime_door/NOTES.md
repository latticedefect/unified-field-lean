# wave_prime_door: the Riemann hypothesis for the odd Hecke waves, reduced to a bound on prime sums (2026-12-24)

Tom, 2026-12-24: "GRH for the waves", then "Build the door".

## Where the Lean went

- Three modules in `Vendor/Whole/Dec24/WavePrimeDoor/`, namespace `RH.WavePrimeDoor`:
  - `Satake.lean`: the arithmetic of a degree-two Euler product (filled by an Opus agent from the skeleton, checked
    here);
  - `Continuation.lean`: Abel summation and the zero argument, for any `L`-series;
  - `Door.lean`: the waves.
- 10 theorems. Every one is on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`, `axioms.out`).
- The three modules build in 6, 15 and 6 s, once their imports are built.

## The door

An odd Hecke wave `ψ` (`RH.BilliardBound.HeckeWave ψ s lam`) has the completed `L`-function `Λ(w) = mellin (gx ψ) w`. On
`Re w > 3/2` it is `c(w) L(w − ½)`, with `L(u) = ∑ b(n) n^{−u}`, `b(p) = λ_p/√p` and local factors
`(1 − b(p) p^{−u} + p^{−2u})⁻¹` (`HeckeWave.euler_one`). The wave's von Mangoldt coefficients are
`Λ_ψ(p^k) = (α_p^k + β_p^k) log p`, with `α_p + β_p = b(p)` and `α_p β_p = 1`. In Lean this is `satakeVM b`, through the
power sums `tpow`.

| theorem | statement |
|---|---|
| `satakeVM_congr` | `satakeVM b` depends on `b` at the primes only |
| `logMul_eq_convolution` | `b(n) log n = ∑_{d ∣ n} Λ_b(d) b(n/d)` for `b` with Hecke's recursion |
| `norm_satakeVM_le` | `‖Λ_b(n)‖ ≤ 2 n⁴` under Hecke's trivial bound `‖b(p)‖ ≤ 2√p` |
| `deriv_LSeries_eq` | `L′(u) = −(∑ Λ_b(n) n^{−u}) L(u)` on `Re u > 5` |
| `exists_continuation` | if `∑_{k ≤ n} f(k) = O(n^r)`, `r ≥ 0`, then `∑ f(n) n^{−u}` agrees with a function holomorphic on `Re u > r` |
| `ne_zero_of_logDeriv` | if `L`, `D` are holomorphic on `Re u > a`, `L′ = −D L` on `Re u > σ₀ ≥ a`, and `L ≢ 0` there, then `L` has no zero on `Re u > a` |
| `factor_diff_ne` | the factor `c` of `euler_one` is holomorphic and nonzero on `Re w > −½` |
| `lambda_ne_zero_of_primeSum` | under `WavePrimeSum lam`, `Λ(w) ≠ 0` for `Re w > 1` |
| `zeros_on_line_of_primeSum` | under `WavePrimeSum lam`, every zero of `Λ` has `Re w = 1` (with `Λ(w) = −Λ(2 − w)`) |
| `waveZerosOnLine_of_primeSum` | `WaveZerosOnLine` from `WavePrimeSum` for every wave |

`WavePrimeSum lam`: for every `ε > 0`, `∑_{k=1}^{n} Λ_ψ(k) = O(n^{½+ε})`.

How the proofs go:
- **The arithmetic.** For each prime, the Satake pair is the two roots of `X² − b(p) X + 1`. The functions `A`, `B`
  defined by `A(n) = ∏ α_p^{v_p(n)}` and `B(n) = ∏ β_p^{v_p(n)}` are completely multiplicative, with `b = A ⋆ B` and
  `Λ_b = (A + B)·Λ`. For completely multiplicative `A`, `(A Λ) ⋆ A = A log`. Multiplying by `log` is a derivation of
  Dirichlet convolution.
- **The continuation.** Abel summation is Mathlib's `LSeries_eq_mul_integral`: the series is `u ∫₁^∞ S(t) t^{−u−1} dt`,
  and that is `u` times the Mellin transform of `S(⌊t⌋)` at `−u`. Mathlib's `mellin_differentiableAt_of_isBigO_rpow`
  makes it holomorphic.
- **The zeros.** `L′ + D L` vanishes on `Re u > 5`, hence on `Re u > a` by the identity theorem. At a zero of order
  `m ≥ 1`, write `L = (u − u₀)^m g`. Dividing by `(u − u₀)^{m−1}` and letting `u → u₀` gives `m g(u₀) = 0`.
- **The waves.** `L` continues as `Λ(u + ½)/c(u + ½)`, holomorphic on `Re u > −1`, and is nonzero at `u = 6`
  (`L_ne_zero`, `GravityLaw/WaveRamanujan/ZeroFree.lean`). Hecke's trivial bound is `HeckeWave.lam_le`.

## What it changes

`WaveZerosOnLine` (`GravityLaw/WaveRamanujan/Zeros.lean`, an open input of `GravityLaw/Root/OpenInputs.lean`) is now
implied by a statement about primes alone. That statement is equivalent to the Riemann hypothesis for the waves'
`L`-functions, so the content left is the bound itself.

The other route the record had, `zeros_on_line_of_dedekindFactor`, asks for `DedekindFactor ψ`: that every zero of the
wave's `L`-function be a zero, with multiplicity, of some `ζ_F`. It is supplied for no wave. For a level-1 Maass form, the
standard conjectures (Selberg orthogonality, Artin reciprocity with Minkowski's theorem) expect it to fail.

## What was searched, and not found

- GRH for GL(2) or Maass-form `L`-functions:
  - in the tree, the three ports, Alpöge's 41 released statements and the web;
  - in ASTERISM's index of OpenAI's math repo, Alpöge's RH tree (`tamnd/riemann-lean`), DeepMind's formal-papers and
    Mathlib, by Maass, cusp form, newform, GL(2), Rankin–Selberg zeros and grand RH.
- Alpöge's RH tree has a GL(2) Rankin–Selberg block (`Development.AutomorphicSpectrum.Proofs.BlockDecomposition`), but
  no zeros theorem for cusp forms.
- grh-compact's Dirichlet method (theta lifts on unitary groups bounding split primes in progressions, Landau through
  quadratic twists, `New/Main.lean`, `New/Endgame/OneSidedCriterion.lean`) is written for Dirichlet characters.
