# rh_jensen: Pólya, RH gives every Jensen polynomial of Ξ hyperbolic (brief R1-17)

Brief: `intake/raw/plans_2026-12-23/stitch_review/briefs/rh_jensen.json` (one candidate, R1-17, verdict keep).
Lean: `Vendor/Whole/Dec24/JensenHyperbolic/` (namespace `RH.JensenHyperbolic`), three modules, all built
(`lake build Vendor.Whole.Dec24.JensenHyperbolic.Polya`, 2026-12-24) and in `Vendor.lean` (`sh scripts/mk_roots.sh`).
Axioms: `Axioms.lean` here, output `axioms.out`: all 70 theorems print `[propext, Classical.choice, Quot.sound]`, no
`sorryAx`.

Normalisation is Griffin–Ono–Rolen–Zagier's, from `Definitions/Def_RH_Jensen_JensenHardyCollapse.lean`:
`γ m = 4 b m · m!/(2m)!`, `b m = ∫_0^∞ u^{2m} Φ(u) du`, `jensenPoly d n = ∑_{j ≤ d} C(d,j) γ(n+j) X^j` (a real
polynomial), `Hyperbolic p := ∀ z : ℂ, aeval z p = 0 → z.im = 0`.

## The proof, in one paragraph

Under RH every zero of `Qn n = ∏_{u ∈ zerosBall n} (X − zOf u)^{mult}` is real, `Qn n` is even, and `κ_n Qn n → Ξ`
locally uniformly (Hadamard). Pull each back to `x = −z²`: `R_N = xPoly (κ_N Qn N)` is real-rooted, and its Taylor
coefficients converge to those of `F(x) = ∑ γ_k x^k/k!` (Cauchy estimates through `TendstoLocallyUniformlyOn.deriv`;
`Ξ^{(2k)}(0) = 4(−1)^k b_k` is `iteratedDeriv_xiLine_even`). For a real-rooted `S`, `S(D) = lc · ∏(D − a)`, and each
`D − a` keeps a real-rooted polynomial real-rooted (Laguerre: the imaginary part of `p'/p = ∑ 1/(z − a)` has one
sign off the axis). So `(R_N^{(n)})(D) X^d` is real-rooted; its coefficients converge to those of the reversed Jensen
polynomial `∑_i C(d,i) γ(n+i) X^{d−i}`. Real-rootedness passes to the limit because it is equivalent to
`|p(x + it)|` being monotone in `|t|`, a closed condition (this replaces Hurwitz). Reversing gives `J^{d,n}`.

## Theorems

### `Vendor.Whole.Dec24.JensenHyperbolic.RealRooted` (Mathlib only, no RH)

`WRR p` (`p : ℂ[X]`): `∀ z, z.im ≠ 0 → p.eval z = 0 → p = 0` (real-rooted, or zero).

- `prod_roots`, `eval_prod_roots`: `p = lc · ∏_{a ∈ roots} (X − a)`, and its value at `z`.
- `eval_derivative_eq`: `p(z) ≠ 0 → p'(z) = p(z) · ∑_{a ∈ roots} (z − a)⁻¹`.
- `WRR.derivative_sub` (Laguerre): `WRR p → r.im = 0 → WRR (p' − C r · p)`. `WRR.derivative_wrr`,
  `WRR.iterate_derivative`: `WRR (p^{(n)})` (Rolle's consequence, here without Rolle).
- `diffOp S = aeval D S`, `D` the derivative on `ℂ[X]`. `diffOp_X_sub_C`: `(D − a) q = q' − a q`.
  `WRR.diffOp`: `WRR S → WRR p → WRR (S(D) p)`. `eval_diffOp_X_pow`:
  `(S(D) X^d)(w) = ∑_{i ≤ d} S_i · d.descFactorial i · w^{d−i}`.
- `MonoIm p`: `∀ x t y, |t| ≤ |y| → ‖p(x + t i)‖ ≤ ‖p(x + y i)‖`. `WRR.monoIm`, `MonoIm.wrr` (they are equivalent);
  `MonoIm.of_tendsto`, `WRR.of_tendsto`: `WRR` passes to pointwise limits of polynomials.
- **`jensen_wrr_of_approx`**: `R N` real-rooted and `k! · (R N).coeff k → α k` for all `k` ⇒
  `WRR (∑_{i ≤ d} C(C(d,i) α(n+i)) X^{d−i})` for all `d n`. This is Jensen–Pólya for any Taylor limit of real-rooted
  polynomials (the Laguerre–Pólya class), not only `Ξ`.
- `sum_eq_pow_mul_sum_inv`, `sum_ne_zero_of_rev`: reversal; a polynomial with real-rooted reversal and nonzero top
  coefficient has no non-real zero.
- **`jensen_ne_zero_of_approx`**: same hypotheses and `α(n+d) ≠ 0` ⇒ `∑_{j ≤ d} C(d,j) α(n+j) w^j ≠ 0` for `w.im ≠ 0`.

### `Vendor.Whole.Dec24.JensenHyperbolic.EvenApprox` (Hadamard approximants of Ξ, even)

Joins the de Bruijn strip route's Hadamard objects (`RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn`: `zerosBall`,
`zStripP`, `Qn`, `tendsto_partialProduct`, `hadamard_B_real`, `Qn_root`, `Qn_roots_strip`, `H_zero_eq_zero_iff`) with
the Jensen route.

- `zP_spec`, `zP_eval`, `xiFactor_half_add'`, `partialProduct_eq'`: the partial product
  `e^{A+Bs} ∏_{u ∈ zerosBall n} xiFactor u s` at `s = ½ + z i` is `zκ A B n · e^{zβ B n · z} · Qn n (z)`.
- `conjZ*`, `zerosBall_conjZ`, `sum_reciprocal_conj`, `zβ_re`: `zβ B n` is purely imaginary.
- `oneSubZ*`, `zerosBall_oneSubZ`, `zOf_oneSubZ`, `zP_neg`: `Qn n (−z) = (−1)^{zD n} Qn n (z)`.
- `zβ_tendsto_zero`, `exp_tendsto_one`, `κP_tendsto'`: `zκ A B n · Qn n → xiLine` locally uniformly.
- **`tendsto_xiApprox`**: `∃ κ, (∀ n, κ n ≠ 0) ∧ (fun n z => (C (κ n) * Qn n).eval z) → xiLine` locally uniformly.
- `eval_Qn_zero_ne_zero`: `Qn n (0) ≠ 0` (else `Ξ(0) = 0`, against `posOnImagAxis_xiLine`).
- **`eval_Qn_neg`**: `Qn n` is even.
- **`wrr_Qn`**: Mathlib's `RiemannHypothesis` ⇒ `WRR (Qn n)`.

The parts up to `κP_tendsto'` restate, under public names, the private declarations `zStripκ`, `zStripβ`,
`partialProduct_eq`, `zStripP_neg`, `β_tendsto_zero`, `κP_tendsto` of `Vendor/Nov05/DeBruijnWired.lean` (lines
1286–1726). They are private there, so they cannot be imported, and the public `stripApprox_zero` only says that some
approximants exist, which does not give evenness. A quick test (`/opt/homebrew/bin/python3`, 20 000 random real-rooted
polynomials, not kept) found that the even part of a real-rooted polynomial, read in `z²`, has non-real zeros in
3 670 cases, so evenness is needed. Making those declarations public in `Vendor/Nov05/DeBruijnWired.lean` would let this
file import them instead; it was not done because the module has 130 importers and other sessions were building.

### `Vendor.Whole.Dec24.JensenHyperbolic.Polya` (the door's input)

- `iteratedDeriv_eval`, `iteratedDeriv_eval_zero`: `p^{(m)}(0) = m! p_m` for polynomial functions.
- `tendsto_coeff_of_tendstoLocallyUniformly`: `P_N → f` locally uniformly ⇒ `m! (P N).coeff m → f^{(m)}(0)`.
- `coeff_odd_eq_zero`: an even polynomial has no odd coefficients.
- `xPoly E = ∑_{k ≤ deg E} (−1)^k E_{2k} X^k`; `coeff_xPoly`, `sum_range_two_mul`; `eval_xPoly`:
  `E` even ⇒ `xPoly E (−z²) = E(z)`; `wrr_xPoly`: `E` even and `WRR E` ⇒ `WRR (xPoly E)`.
- **`xi_laguerrePolya`**: `RiemannHypothesis → ∃ R, (∀ N, WRR (R N)) ∧ ∀ k, k! (R N).coeff k → γ k`
  (Ξ in the Laguerre–Pólya class, in the form Jensen polynomials use; joins `iteratedDeriv_xiLine_even` of
  `RH.Thesis.Polya` with `γ`).
- **`jensen_hyperbolic_of_rh`**: `RiemannHypothesis → ∀ d n, Hyperbolic (jensenPoly d n)`.
- **`jensen_hyperbolic`**: `∀ d n, Hyperbolic (jensenPoly d n)`, from `RH.riemann_hypothesis`. The brief's proposed
  `RH.JensenFill.jensen_hyperbolic (d n) (hd : 1 ≤ d)` is this with the unneeded `hd` dropped (`d = 0` holds too).
- **`riemannHypothesis_iff_jensen_hyperbolic`**: `RiemannHypothesis ↔ ∀ d n, Hyperbolic (jensenPoly d n)` (Pólya's
  equivalence; the converse is the door `RH.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic`).
- **`riemannHypothesis_iff_jensen_hyperbolic_zero`**: `RiemannHypothesis ↔ ∀ d ≥ 1, Hyperbolic (jensenPoly d 0)`
  (the door's own input, both ways).

## What it joins

- The JensenClosed door `rh_of_jensen_hyperbolic` now has its input derived, so it is an equivalence
  (`riemannHypothesis_iff_jensen_hyperbolic_zero`). The degree-2 case `jensen_two_hyperbolic` (Turán, from
  `phi_logConcave`, no RH) is the `d = 2` instance of `jensen_hyperbolic`.
- The de Bruijn strip route's Hadamard approximation (`zerosBall`, `Qn`, `tendsto_partialProduct`) now feeds the
  Jensen route.
- `jensen_wrr_of_approx` holds for any Taylor limit of real-rooted polynomials, so it applies to any function the record
  shows to be such a limit (for example a heat-flow `H t` once a Hadamard approximation of it is proved:
  `HadamardStripApprox` in the de Bruijn route is still a named hypothesis for `t₀ ≠ 0`).

## Not built, with the reason

- Nothing from the brief was dropped. The proof plan named Pólya–Schur multiplier sequences; the operator `S(D)` on
  `X^d` with Laguerre's step was used instead, and Hurwitz's theorem was replaced by the monotone-modulus limit.
- Not filed: no row in `dag/backlog.tsv` or `scripts/intake_modules.tsv`, no `AREA_OF_PREFIX` entry for
  `RH.JensenHyperbolic` in `scripts/viewer.py`, no line in `dag/STATE.md`, no commit. These are shared files and the
  workflow step did not ask for them; the sibling Dec24 folders are not filed there either.
- `lake build` of the whole library, `lake build FinalCheck` and the routes and graph regenerations were not run.
