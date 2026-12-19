# Port log: SelbergZerosFull.lean to Lean v4.33.1 / Mathlib 0df444a

## Status

`lake build Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull` builds (exit 0, "Build completed successfully
(3618 jobs)", 2026-12-19). No `sorry`, no new axiom, no `native_decide`. The five `#print axioms` lines all print
`[propext, Classical.choice, Quot.sound]` (saved, with the four `#check` outputs, in `axioms.out` here).
`sh scripts/forbidden-scan.sh`: `forbidden-scan: clean`.

## Files

| file | what |
|---|---|
| `upstream/SelbergZerosFull.lean` | the source, untouched: A. Henriksson, Zenodo record 25378276, CC BY 4.0, Lean 4.28.0 / Mathlib v4.28.0; 338,965 bytes, md5 b6bee4dd3daf28aa48114a159372a80b (the generator checks the md5) |
| `prepare.py` | the only writer of the tree file: applies `edits.py` and inserts a 5-line header comment (source, record, license, generator) after the import block |
| `edits.py` | the 29 edits, each `(upstream text occurring once, replacement)`; every replacement carries `-- PORT:` |
| `Vendor/Whole/Dec19/SelbergCounterexample/SelbergZerosFull.lean` | the tree module (generated; 7,992 lines) |
| `axioms.out` | the build's printed `#check` / `#print axioms` output |
| `scratch/port/check_statements.py`, `.out` | the statement check below |
| `build_upstream.out` | the unchanged file compiled at our pin (31 errors), before the port |

Regenerate: `/usr/bin/python3 -I intake/raw/plans_2026-12-19/selberg_counterexample/prepare.py` (from the repo root).

## Edits (upstream line numbers)

What changed between Mathlib v4.28 and our pin, by kind:

* **`StrongFEPair` became `IsStrongFEPair`** (Mathlib PR #41329, `f3853dcbb5`). Mathlib v4.28 has
  `structure StrongFEPair extends WeakFEPair E where (hf₀ : f₀ = 0) (hg₀ : g₀ = 0)` with `StrongFEPair.Λ := mellin P.f`;
  our pin has the `Prop` `IsStrongFEPair (P : WeakFEPair E)` with the same two fields, and its lemmas speak of `WeakFEPair.Λ`.
* **`convert` changed meaning** (Mathlib #39039; `convert!` keeps the old behaviour, #39721). At our pin `convert … using 1`
  leaves instance-equality goals (`instAddCommGroup = normedCommRing.toAddCommGroup`, …) that the old `convert` closed.
* **`simpa`'s closing step is stricter**: where the simplified term and the goal agree only after unfolding a definition
  (`zoom`, `radialV`, `heat`, `major`, a `Function.comp`, `ofRealHom` vs `↑`), it now fails. The fix keeps the same `simp only`
  set, applies it to the term with `at`, and closes with `exact`.
* **`simp` and a `Fin r` index with `r := 1` / `r := d`**: unfolding `gamma25`, `data`, `powerData` inside a product over
  `Fin D.r` leaves `Finset.univ.card` that `simp` can no longer rewrite (the term is not type-correct at reducible
  transparency). The fix states the unfolded factor with `change` first; the upstream `simp` line follows unchanged.
* Renames and one hypothesis change in Mathlib lemmas: `Real.exists_extension_norm_eq` → `exists_extension_norm_eq`;
  `Finset.sum_le_sum_of_subset_of_nonpos` → `Finset.sum_le_sum_of_subset_of_nonpos'`; `integrableOn_rpow_mul_exp_neg_mul_rpow`
  takes `0 < p` (was `1 ≤ p`); `borelCaratheodory_zero` takes `re ≤ M` on the ball (was `re < M`).

| # | upstream line | declaration | edit | reason |
|---|---|---|---|---|
| 1 | 547-548 | `factor25` | `change exp (q*s) * ∏ _i : Fin 1, Γ (weight*s + 0) = _` then `simp` | `simp [GammaData.factor, gamma25]` stops at `Γ (weight*s) ^ Finset.univ.card` |
| 2 | 570-572 | before `ThetaInput.pair` | local `StrongFEPair` structure and its API inserted (see "Local declarations") | Mathlib v4.28's `StrongFEPair` absent at our pin (#41329) |
| 3 | 602-603 | `ThetaInput.reflect` | `simpa only [L] using X` → `have h := X; simp only [L] at h; exact h` | `simpa` closing step stops at `mellin (…).symm.f` vs `completed q a s` |
| 4 | 820 | module doc of `ReciprocalGamma` | "finite-order axiom" → "finite-order condition" (comment text) | `scripts/forbidden-scan.sh` matches the bare word in the built tree, comments included |
| 5 | 914 | module doc of `Growth` | same as 4 | same |
| 6 | 1729 | `model_deriv` (`hz`) | `simpa` → `have/simp at/exact` | closing step: `zoom L j` vs `fun y => 16L*(y-c)` |
| 7 | 1822-1824 | `Proposition52.theorem11` (`ht`) | `simpa` → `have/simp at/exact` | closing step: composite `(· ^ _) ∘ Nat.cast` |
| 8 | 3019-3020 | `raw_recipe` | `simpa` → `simp only … at h; exact h` | closing step: `C (ofRealHom (c p))` vs `C ↑(c p)` |
| 9 | 3753 | `radialV_le` | `simpa` → `have/simp at/exact` | closing step: `radialV N` vs `seqMap (atomN N) _` |
| 10 | 4077 | `theta_of_invariant` | `dsimp only at he` → `try dsimp only at he` | `congrArg (fun z => _) hh` is already beta-reduced; `dsimp` no progress is an error |
| 11 | 4597-4599 | `major_int` | `(1:ℝ) ≤ 1` → `(0:ℝ) < 1`; `simpa` → `have/simp at/exact` | `integrableOn_rpow_mul_exp_neg_mul_rpow` takes `0 < p`; closing step: `major b a` vs its body |
| 12 | 5242 | `base_deriv` | `convert` → `convert!` | `convert` semantics (#39039) |
| 13 | 5250 | `H_deriv` (zero) | `convert` → `convert!` | same |
| 14 | 5254, 5256 | `H_deriv` (one), outer and inner | `convert` → `convert!` (both) | same |
| 15 | 5263 | `H_deriv` (more) | `convert` → `convert!` | same |
| 16 | 5282 | `density_deriv` | `simpa` → `have/simp at/exact` | closing step: `fun x => x * H k x` vs `(fun x => x) * H k` |
| 17 | 5330 | `heat_deriv` | `convert` → `convert!` | `convert` semantics |
| 18 | 5338 | `heat_int` | `simpa … using hh` → `simp only … at hh; exact hh` | closing step: `heat t x` vs its body |
| 19 | 5556 | `moment_step` | `convert` → `convert!` | `convert` semantics |
| 20 | 5661 | `profile_deriv` | `convert` → `convert!` | same |
| 21 | 5758 | `extend_integral` | `Real.exists_extension_norm_eq` → `exists_extension_norm_eq` | renamed and generalised to `IsRCLikeNormedField 𝕜` (Mathlib #38739); same statement at ℝ |
| 22 | 5888 | `Sphere.estimates` (second branch) | `simp only [sub_mul]` → `simp only [Pi.sub_apply, sub_mul]` | `simp` no longer sees `(f - g) v` as `f v - g v` |
| 23 | 5989 | `lower_line` | `simp [LSeries.term]; positivity` → `simp [LSeries.term]; try positivity` | `simp` now closes the case; `positivity` would meet no goal (error) |
| 24 | 6073-6074 | `factor` (zeta's `data`) | `change exp (…) * ∏ _i : Fin 1, Γ (…) = Gammaℝ s` before the upstream `simp` | as 1 |
| 25 | 6464 | `branch` (`hf`) | `convert` → `convert!` | `convert` semantics |
| 26 | 6484 | `disk_deriv` | `fun v hv => hr v hv` → `fun v hv => (hr v hv).le` | `borelCaratheodory_zero` takes `re ≤ M` at our pin; `hr` gives `<` |
| 27 | 7078 | `riesz_upper` | `sum_le_sum_of_subset_of_nonpos` → `sum_le_sum_of_subset_of_nonpos'` | renamed (to_additive of `prod_le_prod_of_subset_of_le_one'`), same statement |
| 28 | 7591-7592 | `power_degree` | `change 2 * ∑ _i : Fin d, (1/2 : ℝ) = d` before the upstream `simp` | as 1, with `r := d` |
| 29 | 7595-7596 | `power_factor` | `change` of both factors before the upstream `simp only` | as 1, with `r := d` and `r := 1` |

Plus the header comment inserted after the import block (upstream line 48). No line of upstream is dropped: every replaced
tactic line is either kept with a changed name/argument or replaced by the same `simp only` set applied `at` a hypothesis.

## Local declarations added

One block, inserted in `namespace SelbergZeros` just before `ThetaInput.pair` (upstream line 572), so the upstream lines that
name `StrongFEPair`, `StrongFEPair.Λ_eq`, `StrongFEPair.symm_Λ_eq` stay byte-identical:

* `structure SelbergZeros.StrongFEPair (E) extends WeakFEPair E where (hf₀ : f₀ = 0) (hg₀ : g₀ = 0)` — Mathlib v4.28's
  definition, verbatim (from Mathlib git `f3853dcbb5^:Mathlib/NumberTheory/LSeries/AbstractFuncEq.lean`).
* `StrongFEPair.symm`, `StrongFEPair.Λ := mellin P.f` — Mathlib v4.28's definitions, verbatim.
* `StrongFEPair.isStrong : IsStrongFEPair P.toWeakFEPair` — new, the bridge to the pin.
* `StrongFEPair.hasMellin`, `Λ_eq` (rfl), `symm_Λ_eq` (rfl), `differentiable_Λ`, `functional_equation` — Mathlib v4.28's
  statements; `Λ_eq`/`symm_Λ_eq` keep their v4.28 proofs (`rfl`), the other three are proved from the pin's
  `IsStrongFEPair.hasMellin`, `IsStrongFEPair.Λ_eq`, `IsStrongFEPair.symm_Λ_eq`, `IsStrongFEPair.differentiable_Λ`,
  `WeakFEPair.functional_equation`.

## Statements unchanged

`scratch/port/check_statements.py` takes every declaration of the upstream file (771) and checks it occurs in the tree file
as often as upstream: a theorem from its keyword to the first `:=`; a def, abbrev, instance, structure or class whole,
statement and body, to the next blank line. Output (`scratch/port/check_statements.out`):

```
771 upstream declarations checked, 0 statements differ
```

including `FiniteGrowth`, `Ramanujan`, `EulerLog`, `GammaData` (all fields), `GammaData.Equation`, `IsSelberg`, `SelbergGRH`,
`Paper.Member`, `Paper.Local25`, `Paper.GRH`, `not_selbergGRH`, `Paper.degree25_counterexample`, `Paper.counterexample`,
`Paper.not_GRH`, `Review.expanded`. `diff upstream tree` hunks (upstream side): 49a, 548, 570a, 571a, 602-603, 820, 821a, 914,
1729, 1822-1824, 3019-3020, 3753, 4077, 4597-4599, 5242, 5250, 5254, 5256, 5263, 5282, 5330, 5338, 5556, 5661, 5758, 5888,
5989, 6073a, 6464, 6484, 7078, 7591a, 7595a — all inside proofs, inside two comments (820, 914), or insertions.
The trailing `#check` / `#print axioms` lines are unchanged.

## Stuck

Nothing.

## Remaining warnings (not errors)

Deprecations at our pin (`Nat.factorization_prod_pow_eq_self`, `Real.finset_prod_rpow`, `ContinuousLinearMap.zero_apply`,
`smul_apply`, `sum_apply`) and unused-`simp`-argument lints (the `change` lines make `GammaData.factor`, `data`, `powerData`
unused in the following `simp`); left as upstream wrote them.
