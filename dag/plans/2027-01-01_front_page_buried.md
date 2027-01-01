# What is still buried under the front page (2027-01-01)

Tom, 2027-01-01: "I feel that you've buried some big acheivements", "ther is more burried can we think about this".
From `docs/record/milestones.md` (the minor list whole), the headings and bold leads of every subject record, and a sweep of the folders README never links.
Tom, 2027-01-01: "Rework it". Sections 1, 2 and 4 are in README.md, sixteen main theorems.

The test for moving up: somebody outside the project would recognise it, it is stated in general, and what it rests on can be said in one line.

## 1. Make the main theorems stronger by merging, not longer

| Main theorem now | Add to it | Lean | Limit to state |
|---|---|---|---|
| 1, quantum states are Hecke–Maass forms | Weyl's law for them, `abs(N(T) − T²/24) ≤ 23 T^{5/3}` for `T ≥ 1`; no mass escapes into the cusp (Soundararajan's theorem) | `table_weyl_law`, `noEscape` | level one, odd forms; no hypothesis |
| 2, Einstein's equations as the classical limit | with no condition on the states but bounded energy, Einstein's equations with null radiation as the source; across the walls | `rootII_light`, `rootIIVacuumUnfolded` | Gowdy metrics, `ħ → 0` |
| 4, the SU(N) gap | the area law; no zeros of the partition function near the real couplings, in every large volume; the lightest glueball weighs four links; the string tension from both sides | `wilson_loop_area`, `noZeros_ranges`, `mass_four_links`, `string_two_sides` | strong coupling; the glueball to leading order, for `β ≤ β₀`; the string for `N ≥ 3`, `β ≤ 1/250` |
| 5, Kerr and Hawking | Myers–Perry in every even dimension from four, all spins; Kerr with a cosmological constant of either sign; no real-frequency modes for scalar waves; de Sitter space at `H/2π` | `mpMetric_isVacuum`, `isEinstein_turning`, `hole_noMode_all`, `observer_warm` | below extremality; `ω ≠ 0`, `ω ≠ mΩ₊` |
| 7, the parity of the rank | Birch and Swinnerton-Dyer's product at the centre: if it grows like `C (log x)^r` then `r` is the rank (Goldfeld) | `deepRHCentre_exponent` | that it grows so is open |
| 10, Ramanujan at every prime level | Jacquet–Langlands, Serre's law, Eichler's trace formula: one entry on the supersingular curves | `brandt_hecke_exact_every_level`, `serreMoments_supersingular`, `eichler_trace_formula` | prime level, weight 2; the trace formula for `p ≥ 5` |
| 11, primes in progressions | the least prime `p ≡ a (mod Q)` is at most `K (φ(Q)(1 + log(Q + 1)))²`; Hooley's hypothesis for every `a` | `least_prime_AP_sharp`, `hooleyHypothesis` | see 3 below for Artin |

## 2. New main theorems

- **The parity problem for twin primes is the parity of a rank.** `twin_parity_nodes`, `twinFrey_sign`, `twinParityZ_iff_ranks`. Limit: the last step takes the classical local root numbers as a named input (`TwinFreySign`).
- **Every symmetric power of an odd Hecke–Maass form is one cusp form on `GL_{m+1}`.** `wave_powers`. Limit: on constantterm/gln's theorems, named and not built; level one.

## 3. Artin's primitive root conjecture: proved, by others; a milestone here, not a headline

Checked 2027-01-01 in Formal Conjectures' file and on the Palomar registry. Hooley's theorem from `HooleyHypothesis` has a complete Lean proof (PALOMAR-2026-12-09-000042), and others combined it with OpenAI's
extended Riemann hypothesis on 15 December (PALOMAR-2026-12-15-000073). `hooleyHypothesis` here is the same input. README credits them. A join in the form of `prime_gap_le_246` would only name their theorem.

## 4. Subjects with nothing on the front page: one milestone line each

- The amplituhedron and the cosmohedron: exactly `k` sign flips at `m = 4`; the cosmohedron is a polytope whose faces are nested polygons. `flips_four`, `cosmohedron_faces`
- Ghys's theorem for the cosmological billiard: a closed orbit links the trefoil by the alternating sum of its era lengths. `ghys`
- The Eisenstein series of the modular surface, continued, with its functional equation. `eisCont_functional`
- Euler products of primitive Dirichlet characters on the critical line: `abs(ψ₀(x, χ)) ≤ ε √x log x` outside a set of finite logarithmic measure. `deepRH_almost_every_primitive`
- The Weil form has a positive gap in every box, and it tends to zero. `weil_gap`
- Collatz: no cycle with one or two runs of odd steps but the trivial one (Steiner, Simons). `steiner`, `tworun_simons`
- The thermal state of a clock is unique, and for the energies `log n` it exists only for `β > 1`, with partition function `ζ(β)`. `kms_iff`, `primes_kms`
- A second law for the quantum Gowdy lattice. `gowdy_second_law`
- Penrose's theorem that a moving sphere looks round. `ball_stays_round`

## 5. Leave where they are

- The Hecke polynomial's roots as Kerr horizons: true, and two lines of algebra. At the top it costs the page more than it gives.
- Deligne's bound for `τ`: until its two halves are one Lean theorem.
- `α⁻¹`, the `E₈` family, the 240 of the Casimir force, the tennis racket, the golden ratio at 167: in the model section or the record.

## Axioms printed, 2027-01-01

One guarded Lean run on the compiled modules (25 s). Each prints `[propext, Classical.choice, Quot.sound]` and nothing else:
`RH.GravityLaw.WeylLaw.table_weyl_law`, `RH.GravityLaw.Greybody.hole_noMode_all`, `RH.GravityLaw.Horizon.first_law_of_metric`, `RH.GravityLaw.HoleLattice.cover_isGowdySolution`,
`RH.GravityLaw.MyersPerryVacuum.mpMetric_isVacuum`, `RH.PrimesInAP.least_prime_AP_sharp`, `RH.PrimesInAP.psiAP_bound_uniform`.
