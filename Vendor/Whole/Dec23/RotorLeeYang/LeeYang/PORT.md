# LeeYang: what it is, and what happened to each source file

## What it is

The Lean library of I. D'Ambrosio (Nth Research Collective), "Partition function zeros of ferromagnetic classical rotors with any
number of components are purely imaginary", hexagon:2612.05780v1, December 2026 (the paper is CC BY 4.0). The paper gives its
address as `github.com/Nth-Research-Collective/research`, `projects/lee-yang-rotors`, folder `lean/LeeYang`. The files carry no header with an author or a licence;
they are identified by the table in the paper's section "Formal verification and exact checks", which lists their declarations by name (`Challenge.Thm_1_1_a`,
`MainThm.main_ne_zero`, ...), and by `intake/raw/plans_2026-12-23/rotor_lee_yang/NOTES.md`, which reads the paper. No licence file
of the Lean came with the copy. The library was written for Lean 4.32.2.

The tree's own proof of two of these statements (`RH.RotorLeeYang.leeYangRotors`, `rotorDecay`) was written separately, with the
paper as map; it is in the folder above this one and does not use these files.

`Challenge.lean` holds the definitions and statements and imports only Mathlib; `Solution.lean` proves all of them
(`Solution.answer : Challenge.frozen`). The number of spin components is `D = m + 2`, `m : ℕ`.

| Statement | What it says |
|---|---|
| `Thm_1_1_a`, `Thm_1_1_b` | ferromagnetic rotors, any finite set: `Z(h) ≠ 0` when `Re h_{x,1} > |Im h_{x,⊥}|` at every site; the zeros in a field `z c_x e` are purely imaginary |
| `Thm_1_2_a`, `_b`, `_c` | the same with transverse couplings `K_xy` of norm at most `J_xy` |
| `Thm_1_3` | the same for `D`-component lattice `φ⁴` fields |
| `Cor_1_4_a`, `_b`, `_c` | `M(t)/t` is non-increasing and `M' ≤ χ_⊥ = M/t`; signs of the cumulants, Gaussian bound on the moments; the pressure on `ℤ^ν` exists and is holomorphic on `Ω` |
| `Cor_1_5_a`, `_b`, `_c` | `∇ log Z` is in the closure of `Ω`; truncated correlations are bounded by transverse ones; exponential decay at `Re z > 0`, uniform in the volume |
| `Thm_3_1`, `Thm_4_1` | the heat flow on the sphere creates no zeros in the open Lie ball; Grace's theorem for spheres |
| `Thm_5_1`, `Cor_5_2` | the polynomial versions |

`Joins.lean` (written here, not a source file) states how these relate to the tree's Lee-Yang theorems.

## The files

Source folder: `intake/raw/scratch_rescue_2026-12-24/735210075411/leansrc/` (60 files, as committed at 5e595429b). All 60 were moved.
`import LeeYang.X` became `import Vendor.Whole.Dec23.RotorLeeYang.LeeYang.X`. None was a copy of a module of the tree, none a probe.

- `Ball.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Ball`
- `Block.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Block`
- `Challenge.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Challenge`
- `Chart.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Chart`
- `ChartBox.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.ChartBox`
- `ChartLap.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.ChartLap`
- `Check.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Check`
- `ConvexO.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.ConvexO`
- `Cor14.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Cor14`
- `Cor15a.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Cor15a`
- `Cor15b.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Cor15b`
- `Cor15c.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Cor15c`
- `Core.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Core`
- `Decomp.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Decomp`
- `Defs.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Defs`
- `Dobrushin.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Dobrushin`
- `ExpApprox.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.ExpApprox`
- `FirstZero.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.FirstZero`
- `Flat.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Flat`
- `FlatNull.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.FlatNull`
- `FlatVertex.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.FlatVertex`
- `FlowCalc.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.FlowCalc`
- `FrameExists.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.FrameExists`
- `Gauss.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Gauss`
- `Generic.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Generic`
- `Gibbs.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Gibbs`
- `GraceThm.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.GraceThm`
- `HeatLimit.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.HeatLimit`
- `HeatOps.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.HeatOps`
- `HeatThm.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.HeatThm`
- `HolLog.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.HolLog`
- `Hurwitz.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Hurwitz`
- `ImagZeros.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.ImagZeros`
- `Jet.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Jet`
- `LeeYang.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.LeeYang`
- `LieBall.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.LieBall`
- `Line.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Line`
- `LogLim.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.LogLim`
- `LorentzTrace.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.LorentzTrace`
- `MainThm.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.MainThm`
- `Margin.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Margin`
- `Moments.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Moments`
- `MultiGrace.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.MultiGrace`
- `NoFirstZero.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.NoFirstZero`
- `Param.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Param`
- `Phi4.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Phi4`
- `PolyAux.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.PolyAux`
- `PolyInt.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.PolyInt`
- `PolyThm.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.PolyThm`
- `Pressure.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Pressure`
- `Rotations.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Rotations`
- `SingleSite.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.SingleSite`
- `Solution.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Solution`
- `Spectral.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Spectral`
- `Sphere.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Sphere`
- `Spread.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Spread`
- `Static.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Static`
- `Super.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Super`
- `TubeLemmas.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.TubeLemmas`
- `UniPoly.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.LeeYang.UniPoly`

`Check.lean` is examples and `#print axioms`; it is kept because its examples show that the hypotheses of Theorems 1.1, 3.1 and 4.1 can be met.

## Repairs for this pin (each marked `-- PORT:`), all inside proofs except the one new instance

- `FlowCalc.lean` (`taylor_exp`, twice; `dilation`), `FirstZero.lean` (`step_back`), `NoFirstZero.lean` (`no_first_zero`),
  `HeatLimit.lean`: `simp`/`rw` does not find `zero_smul` for a real scalar on `Co n →L[ℂ] Co n`; it is given as a term.
- `HeatOps.lean`: `heat_hasSum`: `smul_pow` replaced by an induction (`hsp`); `flow_ne_zero`: the commutation and
  `(-t) • L + t • L = 0` given as terms (`hc`, `hz`).
- `NoFirstZero.lean`, `exp_back`: the commutation of `τ • (-A)` and `t₀ • A` proved on vectors.
- `Moments.lean`: new instance `LeeYang.spins_sfinite` (`SFinite` for the product of the sphere measures), used in `Gauss` and `Dobrushin`.
- `Phi4.lean`, `Gi_eval`: a `SigmaFinite` instance whose search times out is given.

Statements changed: none. Proofs left as `sorry`: none. Renamings: none (no module of `Vendor/`, `Theorems/` or `Definitions/`
declares anything in the namespaces `LeeYang`, `Challenge` or `Solution`; `Ports/OpenaiErh` uses the last two with other names).

## Build

`lake build Vendor.Whole.Dec23.RotorLeeYang.LeeYang.LeeYang`: "Build completed successfully (8765 jobs)."
`'Solution.answer' depends on axioms: [propext, Classical.choice, Quot.sound]`

`lake build Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Joins`: "Build completed successfully (9020 jobs)."; its 21 theorems have the same three axioms.
