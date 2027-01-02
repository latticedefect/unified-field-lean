# Prime pairs at almost every gap, from the primes' interference pattern, 2027-01-01

Tom, 2027-01-01: "Almost-every-gap pairs", "I think you're not seeing the heck waves and interference", "you're stuck on old etablished
roads that LEAD NOWHERE", "fucking think", "Go ahead".

## The picture

Put a wave at every prime, `S(α) = Σ_{n ≤ x} Λ(n) e(nα)`. Its intensity `|S|²` is the primes interfering with themselves, and its
`h`-th harmonic is the pair count at gap `h`: `∫₀¹ |S|² e(−hα) dα = Σ_{n ≤ x−h} Λ(n)Λ(n+h)`. At the rational angles `a/q` the primes are
in step (they fill the residues prime to `q` evenly): bright fringes of strength `μ(q)²/φ(q)²`, whose share of gap `h` is
`μ(q)² c_q(h)/φ(q)²`; together they are the singular series `𝔖(h) = 2C₂ ∏_{p ∣ h, p>2} (p−1)/(p−2)` (even `h`), the clocks at 2, 3, 5, …
multiplied out. Off the bright fringes the tree's GRH makes the wave faint (`|S| ≤ x^{7/8} log⁴ x`), and Parseval spreads the faint part
over all gaps: at almost every gap it leaves the pair count at `𝔖(h)(x − h)`.

What this does not give: a named gap. The faint part carries energy `x log x` in all, more than the signal `x` at one gap, and nothing
fixes its phase at `h = 2` (that is the parity step, `2027-01-01_twin_primes_next.md`). Hecke waves at `n` and `n + h` interfere under
spectral control (`Σ d(n)d(n+h)`, `Σ λ(n)λ(n+h)`), but `Λ = μ * log` is not a Hecke wave: the `μ` is the sign.

## Inputs in the tree

`RH.PrimesInAP.riesz_error_chi` (GRH for every `χ ≠ 1`, one constant for every modulus, Riesz-smoothed), `psiAP_bound_uniform` (primes in
every progression, `√x log² x`; modulus 1 is RH for `ψ`), `rieszW_residueClass` (orthogonality), Mathlib's Gauss sums, Dirichlet's
approximation, Parseval on the circle (`hasSum_sq_fourierCoeffOn`).

## Parts (`Vendor/Whole/Jan01/AlmostEveryGap/`, statements fixed and type-checked)

| part | file | main theorems |
|---|---|---|
| defs | `Defs.lean` (built) | `ee`, `primeWave`, `flatWave`, `pairCount`, `arcQ`, `IsBright`, `ramanujanSum`, `fringeTerm`, `singSeries`, `twinConst` |
| A1 | `Fringes.lean` | `harmonic_eq` (the `h`-th harmonic is the pair count), `bessel`, `energy_eq` |
| A2 | `BrightFringes.lean` | `bright_fringe` (`S(a/q+β) = μ(q)/φ(q)·T(β) + O(√(qx) log⁴x (1+|β|x))`), `faint_background` (`|S| ≤ C x^{7/8} log⁴ x` off the fringes) |
| A3 | `SingularSeries.lean` | `fringeTerm_summable`, `singSeries_odd`, `singSeries_even` (`2C₂ ∏ (p−1)/(p−2)`), `half_lt_twinConst`, `singSeries_tail` |
| A4 | `MajorArcs.lean` | `bright_integral`: the bright fringes' share of gap `h` is `Σ_{q ≤ Q} μ²c_q(h)/φ² · (x − h)` up to `C x^{11/4} log¹⁶ x` in mean square |
| A5 | `Assembly.lean` | `almost_every_gap`: `Σ_{h ≤ x} (pairCount x h − 𝔖(h)(x − h))² ≤ C x^{11/4} log¹⁶ x`; `few_exceptional_gaps`; `prime_pairs_almost_every_gap` (all but `C x^{3/4} log¹⁶ x` even `h ≤ x/2` have primes `p, p + h ≤ x`) |

Order: A1 and A2 first; A3 as A1 lands; A4 as A2 lands (it needs A1, A2); A5 last.

- **A1 done**: `harmonic_eq`, `bessel`, `energy_eq`, standard axioms (Parseval `hasSum_sq_fourierCoeffOn`; orthogonality `integral_ee_int`). A3 started.
- **A2 done**: `bright_fringe`, `faint_background`, standard axioms; new on the way, `BrightFringes.psiChi_bound`: GRH for every `χ ≠ 1`,
  `‖Σ_{n≤m} χ(n)Λ(n)‖ ≤ C(1+log(q+1))²√x log²x`, one constant for all moduli (the tree had it only with a factor `φ(N)` or for primitive `χ`). A4 started.
- **A3 done**: `fringeTerm_summable`, `singSeries_odd`, `singSeries_even` (Mathlib's `eulerProduct_hasProd`), `half_lt_twinConst` (`9/16 ≤ C₂`),
  `singSeries_tail` (in fact `≤ e^{3S} x/Q`, Rankin's trick), standard axioms. A5 started, `bright_integral` pending on A4.
- **A4 done**: `bright_integral`, standard axioms (disjoint reduced arcs, Hölder's formula `holder`, `|T(β)| ≤ 1/(2|β|)`, A3's Rankin bound).
- **A5 done** (19:23): `almost_every_gap`, `few_exceptional_gaps`, `prime_pairs_almost_every_gap` (`x₀ = 2⁴¹`), standard axioms. **The target is proved** (join 928).

## On the shtuka of `ℤ` (join 967)

Tom, 2027-01-01: "connec to the stuka of z". `FreyLegs.lean`, standard axioms, built. The sum `n + h = n + h` is the tree's Frey modification
`freyMod n h (n + h)`; a pair at an even gap is exactly that Frey shtuka with two simple legs off the primes of `h` (`pair_iff_two_simple_legs`), its degree is
twice the two-leg shtuka of `E₈^{k+1}` plus `log 16h²` (`pair_degree`), and the weight `Λ(n)Λ(n + h)` is the product of the prime measure's atoms, the two closed
orbits (`pair_weight`). So the main theorem reads on the shtuka (`frey_legs_almost_every_gap`). The twin parity is `(−1)` to the number of legs off `2`
(`nodeSigns_eq_legs`) and is equidistributed (`legs_parity_average`); it does not separate two legs from four, and that is where a named gap stops.
