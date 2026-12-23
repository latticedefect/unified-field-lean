# The `L`-function of an odd Hecke wave on Hartnoll–Yang's table (2026-12-22)

Tom, 2026-12-22: "what is stopping us from taking the fourier coefficients and L function don't we have that", "Build the
continuation", "Restate it", "yeah continue please", "Build the join", "should we write this up and update things".

Everything below is a Lean theorem in `RH.BilliardBound`, built in `Vendor/Whole/Dec22/HartnollAdelic/`, with axioms
`[propext, Classical.choice, Quot.sound]` (`axioms.out`). Links are to commit `6449d057c`.

## In one paragraph

Take any wave of Hartnoll–Yang's kind on their billiard table: smooth, of finite energy, zero on the three walls, a
Laplacian eigenfunction and a Hecke eigenfunction at every prime. Then `Re s = ½`, its Hecke eigenvalues `λ_p` are real with
`|λ_p| ≤ p + 1`, and its Fourier coefficients are `C_n √y K_{s−½}(2π|n|y)` with Hecke's recursion. Normalised by `C₁ ≠ 0`
they make an `L`-function with an Euler product, whose completed form `Λ` (the Mellin transform of `∂_xψ` along `x = 0`) is
entire with `Λ(w) = −Λ(2 − w)` and `Λ(1) = 0`. The answer to their eq. 117: the coefficients are never the Eisenstein values
`2cos(t log p)`, so no GL₁ glue of the local characters exists at every prime. The wave's Rankin–Selberg integral against
the Eisenstein series of the table converges for `σ > 1` and equals `(2π)^{−σ} besselSq · 2|C₁|² ζ(σ) L(Sym², σ)/ζ(2σ)`.

## The hypotheses

[`HeckeWave ψ s lam`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean#L210) is the structure of the wave's properties:

| field | statement | in Hartnoll–Yang's terms |
|---|---|---|
| `smooth` | `ψ` is `Cⁿ` on the upper half plane for every `n` | a smooth Wheeler–DeWitt wave on the `ℍ²` of the BKL billiard |
| `finite_energy` | the energy `|∇ψ|²` is integrable on the table `0 < x < ½`, `x² + y² > 1` | normalisable |
| `ne` | `ψ ≠ 0` somewhere on the table | not the zero wave |
| `inv`, `odd` | `ψ(γz) = ψ(z)` for `γ ∈ SL₂(ℤ)`, `ψ(−z̄) = −ψ(z)` | Dirichlet conditions on the three walls (`HeckeWave.walls`) |
| `lap` | `−y²Δψ = s(1 − s)ψ` | the WDW equation, energy `s(1 − s)` |
| `hecke` | `ψ(pz) + ∑_{j<p} ψ((z + j)/p) = λ_p ψ(z)` at every prime | the Hecke symmetry of their primon gas |

Neither `Re s = ½`, nor `λ_p` real, nor any bound on `λ_p` or `Im s` is assumed. The wave that
[`exists_hecke_wave`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec21/BilliardBound/HeckeWave.lean#L154) constructs is one
([`exists_heckeWave`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean#L416)), so every statement below holds for it.

## The chain

| step | statement | Lean |
|---|---|---|
| spectrum | `Re s = ½` | [`HeckeWave.half`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean#L241) (from [`wave_on_half_line`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec21/BilliardBound/WaveDoor.lean#L108)) |
| | `|λ_p| ≤ p + 1` | [`HeckeWave.lam_le`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean#L295) (`T_p` on `L²` of the tile) |
| | `λ_p` real | [`HeckeWave.lam_real`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean#L309) (`T_p` symmetric on `L²` of the tile) |
| | `ψ` bounded on `ℍ` | [`HeckeWave.bounded`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/RankinAverage.lean#L120) |
| Fourier | `a_n(y) = ∫₀¹ ψ(x + iy) e^{−2πinx} dx` solves Whittaker's equation | [`coef_whittaker`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/Whittaker.lean#L371) |
| | a decaying solution is `C √y K_{s−½}(2π|n|y)` | [`coeff_eq_prof`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveL.lean#L121) (constant Wronskian, ODE uniqueness) |
| | `λ_p C_n = √p (C_{np} + [p ∣ n] C_{n/p})` | [`coeffLine_hecke`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/HeckeCoeff.lean#L229), [`scalar_hecke`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveL.lean#L173) |
| | both, for every `n ≠ 0` | [`HeckeWave.coeff_numbers`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean#L340) |
| `L`-series | `C₁ ≠ 0`; `b = C/C₁` is multiplicative with `b(p) = λ_p/√p` and `|b(n)| ≤ n³`; `∑ b(n) n^{−w} = ∏_p (1 − b(p)p^{−w} + p^{−2w})⁻¹` for `Re w > 4` | [`HeckeWave.euler`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean#L339) |
| completed `L` | `Λ(w) = ∫₀^∞ ∂_xψ(iy) y^{w−1} dy` is entire, and for `Re w > 9/2` equals `4πi C₁ (2π)^{−(w+½)} M(w + ½) L(w − ½)`, `M(z) = 2^{z−1} Γ((z + ν)/2) Γ((z − ν)/2)`, `ν = s − ½` | [`HeckeWave.lambda`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveLambda.lean#L131) |
| | `Λ(w) = −Λ(2 − w)` | [`HeckeWave.fe`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveLambda.lean#L289), from [`mellin_gx_fe`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveLambda.lean#L107) and [`gx_S`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveMellin.lean#L113) |
| | `Λ(1) = 0` | [`HeckeWave.lambda_one`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveLambda.lean#L293) |
| eq. 117 | for no real `t` is `λ_p/√p = 2cos(t log p)` at every prime | [`HeckeWave.no_eisenstein`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveNoGlue.lean#L90) |
| | no `σ` and angles `θ_p` with `λ_p/√p = 2cos θ_p` and `p^{σ+iε}p^{−σ}e^{iθ_p} = 1` at every prime, `ε = Im s` | [`HeckeWave.no_global_character`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveNoGlue.lean#L251), with [`RH.Glue.gl1_glue`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec18/TurokCmHartnollMp/Glue.lean#L59) |
| | for no Dirichlet character `χ` mod `N` and real `t` is `λ_p/√p = χ(p)p^{it} + χ⁻¹(p)p^{−it}` at every `p ∤ N`: no Eisenstein series of any level and character | `HeckeWave.no_twisted_eisenstein` (`WaveNoTwist.lean`), with `HeckeRec.twist_double_pole` |
| | every finite-order idèle-class Hecke character of `ℚ` (OpenAI's `HeckeCharacter ℚ`) is Dirichlet at its unramified primes; so none, twisted by `|·|^{it}`, has `λ_{N(v)}/√N(v) = η(ϖ)N(v)^{it} + η(ϖ)⁻¹N(v)^{−it}` at every unramified `v` | `dirichlet_of_hecke`, `HeckeWave.no_hecke_character` (`HeckeDirichlet.lean`) |
| Rankin–Selberg | `2∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} besselSq (s − ½) σ ∑_n |C_n|² |n|^{−σ}` for `σ > 0`, in `[0, ∞]` | [`HeckeWave.rankin_selberg`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/ShimuraMellin.lean#L510) |
| | finite for `σ > 1`, and `∑_{n ≤ N} |C_n|² ≤ A N^σ` (Ramanujan on average) | [`HeckeWave.rankin_average`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/RankinAverage.lean#L237) |
| | `R(σ) = (|C₁|²/2) ξ(σ) Γ_ℝ(σ)Γ_ℝ(σ + 2ν)Γ_ℝ(σ − 2ν) L(Sym², σ)`; `Λ(Sym², s) := 2R(s)/(|C₁|²ξ(s))` continued with `Λ(Sym², 1 − s) = Λ(Sym², s)` and value `‖ψ‖²/|C₁|²` at `1` | `HeckeWave.rsR_eq_symSq`, `HeckeWave.symSq_completed` (`SymSqCompleted.lean`) |
| | `(σ − 1) ∑ |b(n)|² n^{−σ} → 6‖ψ‖²_tile/(besselSq · |C₁|²) > 0`: a simple pole at `σ = 1`, residue from `(σ − 1)E(z, σ) → 3/π` | `HeckeWave.rankin_pole`, `eisW_residue` (`RankinPole.lean`) |
| | `C_n = C₁ b(n)`; the integral is `(2π)^{−σ} besselSq · 2|C₁|² ∑_{n≥1} |b(n)|² n^{−σ}` | [`HeckeWave.symSq_bridge`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/SymSqJoin.lean#L55) |
| | `∑_e b(p^e)² X^e = (1 + X)/((1 − X)(1 − (b(p)² − 2)X + X²))`; `∑ b(n)² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)` on `Re w > 1` when `∑ |b(n)|² n^{−Re w}` converges | [`sq_local_hasSum_of_summable`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveSymSq.lean#L56), [`sq_eq_zeta_of_summable`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveSymSq.lean#L196), [`symSqL`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveSymSq.lean#L36) |
| | `∑ |b(n)|² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)` for `Re w > 1`, and `2∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} besselSq · 2|C₁|² ζ(σ) L(Sym², σ)/ζ(2σ)` for `σ > 1` | [`HeckeWave.rankin_symSq`](https://github.com/latticedefect/rh-lean/blob/6449d057c7f5962ea032b426cb668c110813782c/Vendor/Whole/Dec22/HartnollAdelic/WaveSymSqJoin.lean#L31) |

## Where it meets the papers

- **2502.02661 §7.1, below eq. 117.** They do not know how the local characters of eq. 117 make a global adelic character.
  The answer: none exists, for any wave of their kind (`HeckeWave.no_global_character`), and in adelic form no finite-order
  idèle-class character of `ℚ`, twisted by `|·|^{it}`, does (`HeckeWave.no_hecke_character`). The global object that glues the
  local factors is the wave's own Euler product (`HeckeWave.euler`). `MISSING.md` A1.
- **2502.02661 §§4.2–4.3, eqs. 45–51.** They take the Mellin transform of the boundary wavefunction along `y = 0` (45) and
  get `L̃(s) = ∑ a_n n^{−iε} n^{−s}` (50), with a reflection condition that carries a minus sign (51). Here the transform is of
  the bulk wave, `∂_xψ` along `x = 0`: `Λ` is entire with `Λ(w) = −Λ(2 − w)`, the same sign. That their `L̃` and this `L`
  agree is not shown.
- **2612.30019 §7.** They expect the completed `L`-function's `Γ` factor from an Archimedean propagator. For the wave, the
  factor is the Mellin transform of the Bessel profile (`mellin_prof` in `WaveLambda.lean`); that it is a propagator is not
  shown. `MISSING.md` C0.
- **2612.30019 §7, the Maaß sigma model.** They say it is forthcoming. The Maaß input on their own table, with its `L`-function,
  symmetric square and Rankin–Selberg integral, is the chain above. `MISSING.md` A4.

## Open

- **Ramanujan–Petersson**, `|λ_p| ≤ 2√p`: open for Maaß forms (Kim–Sarnak's `7/64` is not in Lean). Proved here: `p + 1` at
  every prime, and `2√p` on average (`HeckeWave.rankin_average`). It is the hypothesis of `RH.Glue.wave_adelic` (`LINEUP.md` §6).
- **The `L`-series left of `Re w = 1`.** `L` is reached there only through `Λ`. On `Re w > 1` it converges absolutely and is
  its Euler product (`HeckeWave.euler_one`, `WaveLOne.lean`: `∑ |b(n)| n^{−σ} ≤ ½ ∑ (|b(n)|² + 1) n^{−σ}` with Ramanujan on
  average), and `Λ = Γ·L` holds on `Re w > 3/2`.
- **`L(Sym², s)` entire.** It is continued: `Λ(Sym², s) = 2R(s)/(|C₁|²ξ(s))`, with `R` the other session's continued
  Rankin–Selberg integral, equals `Γ_ℝ(s)Γ_ℝ(s + 2ν)Γ_ℝ(s − 2ν)L(Sym², s)` on `σ > 1`, satisfies `Λ(Sym², 1 − s) = Λ(Sym², s)`,
  and tends to `‖ψ‖²_tile/|C₁|²` at `s = 1` (`HeckeWave.symSq_completed`, `SymSqCompleted.lean`). Holomorphy at the zeros of
  `ξ` is not shown. Before that: the Eisenstein series itself is continued: `E*(z, s) = ξ(2s) E(z, s)` is holomorphic off
  `s = 0, 1` with `E*(z, 1 − s) = E*(z, s)` (`RH.Paths.Scattering.eisStar_eq`, `differentiableAt_eisStar`, `eisStar_one_sub`,
  `EisensteinTheta.lean`, Riemann's theta method), and `(σ − 1) E(z, σ) → 3/π` (`eisW_residue`, `eisensteinE_residue`). So
  the Rankin–Selberg series has an exactly simple pole at `σ = 1` with residue `6‖ψ‖²_tile/(besselSq (s − ½) 1 · |C₁|²) > 0`
  (`HeckeWave.rankin_pole`). Carrying the integral `∫_tile |ψ|² E(·, s)`, and with it `L(Sym², s)`, past `σ = 1` needs the
  growth of `E(z, s)` in `z` (or its Fourier expansion), which is not built.
- **The zeros of `Λ`** in the strip `0 < Re w < 2`. Only `Λ(1) = 0` is proved.
- **Weyl's law.** Infinitely many waves are proved, pairwise orthogonal on the tile (`exists_heckeWave_seq`, `WaveCount.lean`);
  their count below a given eigenvalue, and completeness on `L²` of the table, are not.

## How it was built

Two Claude sessions, committed on `main` in this order:
- `ad8000257` Whittaker;
- `279fee292` the coefficients;
- `4bedd6062` the Euler product;
- `6c54f6348` Shimura's integral;
- `adf92d54a` the continuation and eq. 117;
- `abf7e0105`, `7b6c1a2ed` the restatement for every `HeckeWave`;
- `8318208da` the Mellin step of the integral;
- `51dcbc03c` the functional equation;
- `905bc425a` `λ_p` real and the Sym² series;
- `36d2fde78` Ramanujan on average;
- `57755bbcb` the bridge;
- `6449d057c` the join.

Each module was built with `lake build Vendor.Whole.Dec22.HartnollAdelic.<M>`, and each theorem's axioms were printed with
`lake env lean` (`Axioms.lean`, `axioms.out`). The folder has 355 theorems (`dag/STATE.md`).
