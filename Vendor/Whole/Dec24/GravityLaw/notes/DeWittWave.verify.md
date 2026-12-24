# DeWittWave: check of the Lean by a second agent

Read in full: `DeWittWave.lean`, `DeWittWave/{Geometry,Polar,Separation}.lean`, `Axioms/DeWittWave.lean`, `Defs.lean`,
`notes/DeWittWave.md`; and the definitions used from the tree (`pairD`, `betaVec`, `hypLap`, `table`, `tile`, `Walls`, `HeckeWave`,
`exists_heckeWave_seq`, `lap`, `β₁ β₂ β₃`). Outputs: `compute/sage/gravity_law/DeWittWave/verify/{build,axioms,check}.out`, script `check.py`.

## Compile

- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.DeWittWave`: `Build completed successfully (10961 jobs).`, exit 0 (the module was replayed from
  the existing build, whose inputs lake found unchanged). One style warning, `DeWittWave/Geometry.lean:317`.
- `scripts/lean_queue.sh …/Axioms/DeWittWave.lean`: exit 0; 30 theorems, each `[propext, Classical.choice, Quot.sound]`.
- `sorry|axiom|native_decide|unsafe|implemented_by|#eval|admit|extern|partial def|skipKernel` in the module's files: only the `#print axioms` lines.

## Targets

| # | verdict | Lean | statement |
|---|---|---|---|
| 1 | ok | `Geometry.lean:37,40,43,48,58,66` | form, constant metric δ−1, Lorentzian (P = columns (1,1,1)/√6, (1,−1,0)/√2, (1,1,−2)/√6), inverse δ−½. The join to `pairD 3` is on rational vectors, the domain of `pairD`; it fixes every entry |
| 2 | ok | `Polar.lean:29,32,41` | `wdwOp` is by definition `waveOpC dewittMetric`; the sum formula is proved from `christoffel = 0` |
| 3 | ok | `Geometry.lean:100,115,243,247,260,302,316,321` | bijection onto {dewitt < 0, sum > 0}; `ContDiffOn ℝ ⊤` both ways; bijection of {s > 0} × `table` onto 0 < v₀ < v₁ < v₂, nonempty; the walls through the tree's three lemmas |
| 4 | ok | `Polar.lean:179,229` | c1 = −½, c2 = +½, only hypothesis C² on the nappe; the `hypLap` form follows with its sign −y²(∂x²+∂y²) |
| 5 | ok | `Separation.lean:81,183,224,276,298` | iff, for F of class C²; Euler equation (s²R′)′ = −μR; all solutions for s₀ ≠ ½, and the log solution at s₀ = ½, where the target's list has only one function |
| 6 | ok | `DeWittWave.lean:312` | no hypothesis; smooth, equation, wall limits, independence on the chamber, polar formula, Re = ½, `HeckeWave`. The apex v = 0 is left out of `wallPoint` (:81); `wdwWave_apex` (:216) proves the limit fails there, so the target cannot include it |
| 7 | ok | `DeWittWave.lean:330,345` | modulus s^(−½); the phase is −γ log s, not +γ log s: the target's sign is wrong for s^(−s_j) |

Not empty: `HeckeWave` is inhabited by `exists_heckeWave_seq` (no hypothesis, standard axioms), `wdwWave_solves` applies `separation` to these
waves, `chamber_nonempty`. `wallPoint` holds e.g. at (0,1,2), (1,1,2), (1,2,2), (0,0,1). No hypothesis is an open Prop.

## Numbers (`check.py`, mpmath, derivatives taken in v)

- Polar form on a non-polynomial F at three points, one with x < 0: difference below 1e−39.
- `wdwOp = 0` for s^(−s₀)ψ and s^(s₀−1)ψ with ψ = y^{s₀} and ψ = sin(2πx)√y K_{iγ}(2πy); the wrong exponent s^{s₀} gives 5.6·|F|.
  The 6e−16 residual for the second ψ is the double-precision rounding of γ in s₀.
- (2 + 3 log s)s^(−½)√y at s₀ = ½: 2e−41. `time_factor`: 5e−17; with the opposite sign of the phase 1.4.
- Toward the null ray (0,0,1) the first Fourier mode falls 3e−8, 1e−18, 2e−55.
- 20000 random points: no counterexample to v₀ + v₁ > 0 on the nappe or to chamber ⇔ table.

## Text that says more than the Lean

- `Separation.lean:174`: the docstring speaks of combinations and of first and second derivatives; `hasDerivAt_pow2` is the derivative of
  c·u^c/u for a single power (the first derivative is `hasDerivAt_pow`, :119).
- `notes/DeWittWave.md:3-4`: "vanish on the three walls" without the exception of the apex, which the file gives at :47-50.

The DeWitt form is a definition here, as target 1 asks; the module does not derive it from `RH.GravityLaw.ricci`.
