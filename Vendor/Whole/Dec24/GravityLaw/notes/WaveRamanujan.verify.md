# WaveRamanujan: verification

Files read in full: `WaveRamanujan.lean`, `WaveRamanujan/{Door,MultOne,Zeros,SymSq,Erh}.lean`, `Axioms/WaveRamanujan.lean`,
`notes/WaveRamanujan.md`. Upstream read: `HeckeWave` (Dec22/HartnollAdelic/WaveCoeff.lean:209), `exists_heckeWave`
(WaveCoeff.lean:416), `RH.Glue.wave_adelic` (WaveGlue.lean:71), `hy_level_pages` (HYLevel.lean:206), `Unterberger84`,
`BoostDecay`, `unterberger84_iff` (UnterbergerTower.lean:267, 417, 457), `SymTrivial` (SymPowerDoor.lean:78),
`exists_heckeWave_seq` (WaveCount.lean:372), `Alpoge.ExtendedRiemannHypothesis.Statement`
(Dec13/AlpogeStatements/ExtendedRiemannHypothesis.lean:10), `RH.AlpogePortErh.erh` (Dec24/AlpogePortErh/PortErh.lean:39).

## Compile (through check.sh)
- `sh check.sh Vendor.Whole.Dec24.GravityLaw.WaveRamanujan`: `Build completed successfully (16561 jobs).`, exit 0
  (`scratch/WaveRamanujan/verify/build.out`).
- `sh check.sh Vendor/Whole/Dec24/GravityLaw/Axioms/WaveRamanujan.lean`: exit 0; all 22 theorems print
  `[propext, Classical.choice, Quot.sound]` (`scratch/WaveRamanujan/verify/axioms.out`).

## Forbidden constructs
`grep -nE '\b(sorry|axiom|native_decide|unsafe|implemented_by|admit|extern)\b|#eval|partial def'` over the seven files: no hits.

## Domain
`HeckeWave` is inhabited: `exists_heckeWave` and `exists_heckeWave_seq` are used by `wave_adelic_of_rp` and `exists_lam_ne_seq`,
whose axiom lines are standard. The hypotheses are not contradictory.

## Targets
1. **ok**: `unterberger84_iff_ramanujan` (Door.lean:98). It needs only `HeckeWave`, `[Fact p.Prime]` and `ψ z₀ ≠ 0`. BoostDecay
   comes from `HeckeWave.bounded`, period one from `inv`, and the real eigenvalue from `lam_real`. `Unterberger84` is the
   upstream definition (a bound on `R^j U^i F z₀`), so it is not trivial.
2. **conditional** on `RamanujanPetersson` (Door.lean:112). The bound itself is not proved; the Prop is just the target
   restated. `rp_iff_unterberger` and `rp_iff_symTrivial` are true equivalences. `wave_adelic_rp` and `wave_adelic_of_rp`
   (Door.lean:156, 180) take `hRP`. They are a corrected form of `RH.Glue.wave_adelic` that uses `≤` in place of the strict
   `<`, which is a stronger conclusion. `hy_level_pages` is a statement about Brandt `HalfStepFamily`s, so it has no wave
   instance. `hy_level_waves` (Door.lean:199) restates it for waves under `hRP`. Neither corollary holds "with no input".
3. **conditional** on `WaveZerosOnLine` (Zeros.lean:253), with the reduction `waveZerosOnLine_of_dedekindFactor`
   (Erh.lean:24) to the unproved `DedekindFactor` (Zeros.lean:260). The centre line comes out right: the upstream `fe` is
   `Λ(w) = −Λ(2−w)`, so `Re w = 1`, and the strip is `½ < Re w < 3/2`. `wave_L_inputs` lists the inputs the tree has.
   The target asked for the missing input to be supplied, and it is not.
4. **conditional**: 4a on `SymSqEntire` (SymSq.lean:102); `symSq_extend` (SymSq.lean:29) proves the removable singularities
   at 0 and 1 with no hypothesis. 4b `symTrivial_two_rp` (Door.lean:147) on `RamanujanPetersson`.
5. **conditional** on `MultiplicityOne` (MultOne.lean:181) through `exists_lam_ne_of_mult` (MultOne.lean:186).
   `proportional` and `exists_lam_ne` are unconditional and cover only the case `s₂ ∈ {s₁, 1−s₁}`.

## Defects
- MultOne.lean:171 `exists_lam_ne_seq` is empty in substance. Its antecedent `i ≠ j ∧ s j ∈ {s i, 1 − s i}` is never met for
  the family of `exists_heckeWave_seq`. That family is indexed by distinct eigenvalues of `Pop`, the square of a
  point-pair-invariant smoothing operator. On a Laplace eigenfunction, `Pop` acts by a function of `s(1−s)`, so the same
  `s` up to `1 − s` forces the same `Pop` eigenvalue. The Lean does not prove this emptiness. The theorem still says nothing
  about distinct basis waves.
- Zeros.lean:296 docstring of `wave_L_inputs` calls the last conjunct the Rankin–Selberg series `∑ |b(n)|² n^{−σ}`. The Lean
  (Zeros.lean:306) states `Summable (‖b n‖ * n^{−σ})`, which is absolute convergence of `L` and not Rankin–Selberg. The
  report and notes/WaveRamanujan.md:47-48 repeat the mislabel.
- SymSq.lean:100-101 docstring of `SymSqEntire` places it as "the input of the trivial bound on its symmetric square". No
  Lean statement derives `SymTrivial` from `SymSqEntire`; the notes say so themselves (notes:58-59).
- Zeros.lean:257-259, 275-276: `DedekindFactor ψ` with `lambda_one` (`Λ(1) = 0`) forces the entire continuation of
  `(u − 1) ζ_F(u)` to vanish at `u = ½`. The route needs a number field `F` with that property, in addition to the
  divisibility. This is a fact about the hypothesis, recorded so the route is read correctly.
- Door.lean:178-179 docstring "`RH.Glue.wave_adelic` with no input": the theorem takes `hRP : RamanujanPetersson`.

## Quick numeric check
`scratch/WaveRamanujan/verify/euler_check.py` (output `euler_check.out`) checks two conventions:
- The Euler factor `(1 − bX + X²)⁻¹` expands with Hecke's recursion `b(p^{k+1}) = b·b(p^k) − b(p^{k−1})` (series
  1.47275405007364 = closed form).
- With the unnormalised `λ = √p·b`, `λ² ≤ 4p` holds exactly when the Satake root has modulus 1 (p = 2, 3, 5; b = 1.9, 2.0,
  2.1).

Both agree with the statements' conventions.
