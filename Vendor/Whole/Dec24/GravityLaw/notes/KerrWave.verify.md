# KerrWave: check of the statements

Files read in full: `KerrWave.lean`, `KerrWave/{Contracted,Separation,Fields,Hidden,Temperature,Join,Static}.lean`,
`Axioms/KerrWave.lean`, `notes/KerrWave.md`; also `Defs.lean`, `Horizon/Basic.lean`, and the definitions `kerr`, `rp`, `rm`, `D`,
`omp`, `omm`, `tL`, `tR`, `lap`.

- Build: `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.KerrWave` printed `Build completed successfully (10898 jobs).`
- Axioms: `scripts/lean_queue.sh …/Axioms/KerrWave.lean` exits 0; 30 theorems, each `[propext, Classical.choice, Quot.sound]`.
- Forbidden words (sorry, axiom, native_decide, unsafe, implemented_by, #eval, admit, extern, partial def): no hit.
- Numbers: `compute/sage/gravity_law/KerrWave/verify/check.sage`, output `check.out`. A quick test at a few points, 200 bits. The wave operator is built
  there from the metric matrix, its inverse and Christoffel symbols. All differences are below 1e-54.

| Target | Lean | Verdict |
|---|---|---|
| 1 | `Separation.lean:154` `sig_mul_waveOpC_mode`, `:194` `_div` | ok. `waveOpC` of `Defs` on `kerrBL`; `quad_kerrBL` and `eq_kerrBL_of_quad` tie it to `RH.QueensKerr.kerr`. Every sign as in the target; holds also between the horizons, for a < 0, M < 0 and a² > M² (tested) |
| 2 | `Separation.lean:218` `separation`, `:251` `separation_of_ne_zero` | ok. One `K` for all of `I` and `J`; `I`, `J` nonempty through the nonvanishing hypotheses |
| 3 | `Hidden.lean:190` `cms_brackets`, `cmsBar_brackets`, `cms_commute`, `:378` `cas_cms_eq_nearOp`, `cas_cmsBar_eq_nearOp`, `nearOp_mode3`, `:413` `radialOp_eq_near` | ok. Range `0 < M`, `a ≠ 0`, `a² < M²`, `r > r₊` (the fields divide by `T_R` and `a`). Dropped: `(r² + 2M(r+2M)) w²`; the constant `a²w² − 2amw` is stated apart |
| 4 | `Join.lean:346` `casimir_eq_neg_lap_iff`, `:293` `cas_weight`, `:366` `static_separation`, `Static.lean:179` `staticWave_solves`, `KerrWave.lean:33` | ok. Exact relation with a minus sign: `l(l+1) = −lap 2 s` iff `s = l+1` or `s = −l` |

Hypotheses: `SubExtremal 1 (3/5)` holds, `outside` and `kerrExterior` are nonempty (`outside_nonempty`, `exterior_nonempty`), and `kerrBL`
satisfies the hypotheses of `kerr_wave_casimir`. No named `Prop` is assumed.
`nearOp` is written in closed form, but `sig_mul_waveOpC_eq_casimir` (`Join.lean:75`) ties it to `waveOpC`, so it is not put in by hand.

## Text that says more than the Lean

- `KerrWave/Hidden.lean:20` "`Temperature` proves that the operator determines them": `temperature_right`, `temperature_left` give only `β²`,
  and only inside the family `fam` with `α = 0`, or with `u₂ = v₀ = 0`. `Temperature.lean:10` has the same claim.
- `KerrWave/Temperature.lean:75` (docstring of `temperature_right`) says "a triple" without saying that it is of the form `fam`; the
  docstring of `temperature_left` does give the form.
- `KerrWave.lean:15` and `:25` say the Kerr metric gives `s(1 − s)`; the eigenvalue proved is `−s(1 − s)`.
- `notes/KerrWave.md`, on `cas_weight`: the azimuthal number "need not be an integer". It is `−i(M + √(M² − a²))s/a`, real only for `Re s = 0`.
  So on `Re s = ½` it is never an integer and `weight` is never `2π`-periodic in `φ`. The docstring at `Join.lean:291` does not say so.
  Nothing in the module gives a `2π`-periodic function with `s` on the half line.
