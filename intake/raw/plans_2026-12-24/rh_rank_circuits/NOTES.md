# rh_rank_circuits (2026-12-24): OpenAI's RankCircuits ξ is Riemann's ξ at ℚ and the completed Dedekind zeta function at Galois K; their RH ℚ and RH K from the proved roots; von Koch's converse over ℚ and over every Galois K

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

This unit builds the brief `intake/raw/plans_2026-12-23/stitch_review/briefs/rh_rank_circuits.json`, its one candidate
R1-03 (checker: keep). The candidate's proposed Lean (ℚ only) is built in full, and so is the general Galois `K` that its
proof plan names. 46 theorems, no `sorry`. Every one has the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`): `axioms.out`, the output of `lake env lean Axioms.lean`.

## Where the Lean is

Namespace `RH.RankCircuitsRH`, four modules in `Vendor/Whole/Dec24/RankCircuitsRH/`:

- `Vendor.Whole.Dec24.RankCircuitsRH.XiZeta`: OpenAI's `ξ_ℚ` against Mathlib's `ζ`, their `Spectrum ℚ`, their `RH ℚ`.
- `Vendor.Whole.Dec24.RankCircuitsRH.VonKochConverse`: their effective PNT and `psi_effective ℚ` read as Mathlib's
  `θ` and `ψ`. Von Koch both ways over ℚ.
- `Vendor.Whole.Dec24.RankCircuitsRH.GaloisRH`: `ξ_K` against Mathlib's `dedekindZeta K`, and their `RH K` from their
  ERH, for every Galois `K`.
- `Vendor.Whole.Dec24.RankCircuitsRH.NFVonKochConverse`: the record's `Λ_K`, `ψ_K` are their weights. The record's
  `PsiBoundK K` and `LcmBoundK K` hold for every Galois `K`.

Each was checked with `lake env lean <file>` and built with `lake build <module>`. Each `lake env lean` ran in about
10 s. The RankCircuits names are written as `Zeta.<name>` under `open OAI.NumberTheory.RankCircuits`, and their `RH` in
full (`OAI.NumberTheory.RankCircuits.Zeta.RH`), as the checker asked. Their `ratGal` is used as
`attribute [local instance]`, as their `PNT.lean` does.

The modules are not in `Vendor.lean`, `scripts/intake_modules.tsv`, `dag/backlog.tsv`, `dag/STATE.md` or the viewer's
`AREA_OF_PREFIX` yet. The main session files them.

## The theorems

`Zeta` is `OAI.NumberTheory.RankCircuits.Zeta` (the RankCircuits analytic tree, `Ports/OpenaiErh/OAI/NumberTheory/RankCircuits/Analytic/Zeta/`).

### `XiZeta` (K = ℚ)

- `logits_rat_hasSum (hs : 1 < s.re) : HasSum (fun p : Nat.Primes ↦ -log (1 - p^(-s))) (Zeta.logits ℚ s)`. Their
  Euler logarithm `∑_{p,k} p^{−ks}/k` sums prime by prime to `∑_p −log(1 − p^{−s})`. Joins their `DirSeries.total`
  over `PP = Primes × ℕ+` (with `coeff_rat = 1`) to Mathlib's `Complex.hasSum_taylorSeries_neg_log`.
- `exp_logits_rat (hs : 1 < s.re) : cexp (Zeta.logits ℚ s) = riemannZeta s`. Joins their `logits ℚ` to Mathlib's
  `riemannZeta_eulerProduct_exp_log`.
- `copies_rat : Zeta.copies ℚ = 1`. From their `copies_eq`, `d_rat`, `k_rat`.
- `regular_rat (s) : Zeta.regular ℚ s = s / 2 * Gammaℝ s`. Their archimedean factor `s e^{C s} (Γ(s/k)/2)^{copies}`
  at ℚ (`C ℚ = −(log π)/2` from `rdLog_rat`, `d_rat`, `k_rat`) is Mathlib's `Γ_ℝ(s) = π^{−s/2} Γ(s/2)`.
- `xi_rat_of_one_lt (hs : 1 < s.re) : Zeta.xi ℚ s = s * (s - 1) / 2 * completedRiemannZeta s`. Their `formula` at ℚ with
  the two lines above and `riemannZeta_def_of_ne_zero`.
- `xi_rat (s) : Zeta.xi ℚ s = s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2`, on all of `ℂ`. Their `xi_entire` and
  Mathlib's `differentiable_completedZeta₀`, by the identity theorem from `Re s > 1`. Their `ξ_ℚ`, built from
  their degree measure `Zeta.charge`, is Riemann's `ξ`.
- `pole_rat : Zeta.pole ℚ = 1 / 2`. Their Haar residue constant (`xi_one`) at ℚ.
- `xi_rat_completed (h0 : s ≠ 0) (h1 : s ≠ 1) : Zeta.xi ℚ s = s * (s - 1) / 2 * completedRiemannZeta s`.
- `normxi_rat (s) : Zeta.normxi ℚ s = s * (s - 1) * completedRiemannZeta₀ s + 1`. Their normalised `ξ` is twice
  Riemann's.
- `normxi_rat_zeta (hs : 0 < s.re) (h1 : s ≠ 1) : Zeta.normxi ℚ s = s * (s - 1) * (Gammaℝ s * riemannZeta s)`.
- `spectrum_zeta_zero (w : Zeta.Spectrum ℚ) : riemannZeta w.z = 0 ∧ 0 < w.z.re ∧ w.z.re < 1`. Their `Spectrum.root` and
  `Spectrum.strip` (from their `zeros_strip`) read through `normxi_rat_zeta`.
- `spectrum_iff (z) : (∃ w : Zeta.Spectrum ℚ, w.z = z) ↔ riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1`. Their spectrum lies
  over exactly the nontrivial zeros of Mathlib's `ζ`. Uses their `order_cast`.
- `order_rat (h0 : 0 < z.re) (h1 : z ≠ 1) : analyticOrderAt (Zeta.normxi ℚ) z = analyticOrderAt riemannZeta z`. The
  factor `s (s − 1) Γ_ℝ(s)` is analytic and nonzero there. Uses Mathlib's `differentiable_Gammaℝ_inv` and
  `analyticOrderAt_mul`.
- `spectrum_fibre (h0 : 0 < z.re) (h1 : z.re < 1) : analyticOrderNatAt (Zeta.normxi ℚ) z = analyticOrderNatAt riemannZeta z`.
  The fibre of `Spectrum ℚ` over `z` is `Fin` of this number. So `Spectrum ℚ` is the multiset of nontrivial zeros of
  `ζ`, and their zero sums (`waves`, `mass`, `packet`) run over those zeros with multiplicity.
- `rh_rat_of (h : RiemannHypothesis) : OAI.NumberTheory.RankCircuits.Zeta.RH ℚ`. The door from Mathlib's statement to
  their hypothesis.
- `rh_rat : OAI.NumberTheory.RankCircuits.Zeta.RH ℚ`. `rh_rat_of RH.riemann_hypothesis`.

### `VonKochConverse` (K = ℚ)

- `pnt_effective_of (h : RiemannHypothesis) : PNT.Effective` and `pnt_effective : PNT.Effective`. Their
  `Zeta.effective`, with its hypothesis `RH ℚ` supplied: `|W(x) − eˣ| ≤ C e^{x/2} (1 + x)²` for `x ≥ 0`.
- `W_log (hy : 0 < y) : PNT.W (Real.log y) = Chebyshev.theta y`. Their `W` (by `W_eq_sum`) is Mathlib's `θ`.
- `theta_effective_of (h : RiemannHypothesis)` and `theta_effective`:
  `∃ C > 0, ∀ y ≥ 1, |θ(y) − y| ≤ C √y (1 + log y)²`. Their effective PNT in Mathlib's `θ`.
- `psi_rat_log (hx : 0 < x) : Zeta.psi ℚ (Real.log x) = Chebyshev.psi x`. Their prime-power sum `∑_{k log p ≤ t} log p`
  is Mathlib's `ψ`, through Mathlib's `vonMangoldt_apply_pow`, `vonMangoldt_apply_prime`, `vonMangoldt_ne_zero_iff`,
  `Nat.Prime.pow_inj'`.
- `psiBound_of_zetaRH (h : Zeta.RH ℚ) : RH.VonKoch.PsiBound`. Their `psi_effective ℚ` at `t = log x`, with
  `(1 + log x)² ≤ 4 (log x)²` for `x ≥ e` (constant `4C`, threshold `e`).
- `psiBound_of_rh (h : RiemannHypothesis) : RH.VonKoch.PsiBound`. Von Koch's converse, as an implication.
- `psiBound : RH.VonKoch.PsiBound` and `lcmBound : RH.VonKoch.LcmBound`. From the root, the second through
  `RH.VonKoch.lcmBound_iff_psiBound`.
- `rh_iff_psiBound : RiemannHypothesis ↔ RH.VonKoch.PsiBound` and `rh_iff_lcmBound`. `psiBound_of_rh` with the record's
  door `RH.VonKoch.riemannHypothesis_of_psiBound`.
- `zetaRH_rat_iff : Zeta.RH ℚ ↔ RiemannHypothesis`. One way is `rh_rat_of`. The other is `psiBound_of_zetaRH` and then
  the record's von Koch door, so their `RH ℚ` gives Mathlib's RH through their own explicit formula.

### `GaloisRH` (K Galois over ℚ, `K : Type`)

- `exp_logits_real (hσ : 1 < σ) : HasSum (fun I : Zeta.II K ↦ exp (-σ log N(I))) (exp (Zeta.logits K σ).re)`. Their Mellin
  computation (`moment_mellin`: `moment = infFactor · ∑_{I ≠ 0} N(I)^{−σ}`) against their Euler evaluation
  (`moment_form`: `moment = infFactor · exp (logits)`).
- `dedekindZeta_eq_exp_logits_real (hσ : 1 < σ) : NumberField.dedekindZeta K σ = cexp (Zeta.logits K σ)`. The previous line
  with OpenAI's ERH tree's `Artin.Dedekind.weight_sum` (`ζ_K = ∑_I N(I)^{−s}`, the zero ideal contributing `0`). Joins
  their RankCircuits tree to their Transcendence/ERH tree and to Mathlib's `dedekindZeta`.
- `exp_logits_eq_dedekindZeta (hs : 1 < s.re) : cexp (Zeta.logits K s) = NumberField.dedekindZeta K s`. Identity theorem
  on `Re s > 1`, using their `deriv_logits`, `axis_freq` and Mathlib's `LSeries_analyticOnNhd` (abscissa `≤ 1` from
  their `Artin.Dedekind.lsum`).
- `xi_eq_dedekindZeta (hs : 1 < s.re) : Zeta.xi K s = Zeta.regular K s * ((s - 1) * NumberField.dedekindZeta K s)`. Their
  `ξ_K` is the completed Dedekind zeta function.
- `xi_eq_regular_mul (hg : Differentiable ℂ g) (hgz : ∀ s, 1 < s.re → g s = (s - 1) * dedekindZeta K s) (hs : 0 < s.re) :
  Zeta.xi K s = Zeta.regular K s * g s`. Identity theorem on `Re s > 0`, with `regular K` analytic there (their
  `regular_jet`).
- `rh_of_criticalLine (hCL : OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine) : Zeta.RH K`. Their ERH statement
  gives their RankCircuits `RH K`. The strip zeros of `ξ_K` are zeros of their `g`, since `regular K` has no zeros on
  `Re s > 0` (`regular_jet … .nz`). Joins OpenAI's two constructions of the same function: the entire `(s − 1) ζ_K`
  of the ERH tree and the `ξ_K` of RankCircuits, built from their degree measure `Zeta.charge`.
- `rh_galois : Zeta.RH K`. From their theorem `dedekindZeta_criticalLine`.
- `psi_effective_galois : ∃ C > 0, ∀ t ≥ 0, |Zeta.psi K t - exp t| ≤ C exp(t/2) (1 + t)²`. Their `psi_effective K` as a
  theorem: the prime ideal theorem with square-root error, in their prime-power form, for every Galois `K`.

### `NFVonKochConverse` (K Galois)

- `prime_over (hP : P.IsPrime) (h0 : P ≠ ⊥) : ∃ p : Nat.Primes, P ∈ Zeta.Over K p ∧ absNorm P = p ^ Zeta.ffac K p`. From
  their `Pr.of_max` and `norm_over`.
- `vonMangoldtK_pow (p) (m : ℕ+) : RH.NFIdeals.vonMangoldtK K (p ^ m) = Zeta.von K (p, m)`. The record's
  `Λ_K(p^m) = ∑ log N(P)` over the primes with `N(P)^k = p^m` is their weight `[f_p ∣ m] f_p g_p log p`. Uses their
  `gfac` as `ncard` of `primesOver`.
- `vonMangoldtK_prime_pow (h : vonMangoldtK K n ≠ 0) : ∃ p m, p ^ m = n`.
- `mem_through_log (hx : 0 < x) (q) : q ∈ DirSeries.through (log x) ↔ q.1 ^ q.2 ≤ ⌊x⌋₊`.
- `psi_galois_log (hx : 0 < x) : Zeta.psi K (Real.log x) = RH.NFIdeals.psiK K x`. Their `ψ_K` is the record's `ψ_K`.
- `psiBoundK_of_zetaRH (h : Zeta.RH K) : RH.NFVonKoch.PsiBoundK K`. Their `psi_effective K` is the record's von Koch bound
  for `K`.
- `psiBoundK_galois : RH.NFVonKoch.PsiBoundK K` and `lcmBoundK_galois : RH.NFVonKoch.LcmBoundK K`, for every Galois `K`.
  The second goes through `RH.NFVonKoch.lcmBoundK_iff_psiBoundK`. This is the converse of the record's door
  `RH.NFVonKoch.ne_zero_of_psiBoundK`.
- `zetaRH_of_psiBoundK (h : PsiBoundK K) (hg : Differentiable ℂ g) (hg1 : g 1 ≠ 0) (hgz : …) : Zeta.RH K`. The record's door
  with an entire continuation of `(s − 1) ζ_K` gives their `RH K`. It uses `ne_zero_of_psiBoundK` on `Re s > ½`,
  `xi_eq_regular_mul`, and their `xi_symm` for `Re s < ½`.

## Lines of the record this contradicts (not edited here)

- `Vendor/Whole/Dec12/VonKoch/VonKoch.lean`, the docstrings of `LcmBound` and `PsiBound`, say "the converse is not
  built". It is `psiBound_of_rh`, and the two directions together are `rh_iff_psiBound` and `rh_iff_lcmBound`.
- `Vendor/Whole/Dec12/VonKoch/NFVonKoch.lean`, module docstring: "The converse, that their ERH gives the `lcm` bound …
  needs the explicit formula for `ζ_K` and is not built." For Galois `K` it is `lcmBoundK_galois`, from OpenAI's
  explicit formula in RankCircuits.

These two files were not changed in this pass. A docstring change gives them new oleans, and every module that imports
them is then rebuilt, in a tree other sessions are compiling. The main session corrects them when it files this unit.

## Not built, and why

- PsiBoundK for a number field that is not Galois. RankCircuits defines `Spectrum K`, `RH K`, `psi_effective` and
  `coeff` only under `[IsGalois ℚ K]` (`Peel.lean`, `Modulus.lean`, `Split.lean`). The weight `f_p g_p` with one
  inertia degree per prime is the Galois case. This construction gives nothing for other fields.
- Multiplicity at a Galois `K` (`analyticOrderAt (normxi K) z` against the order of OpenAI's `g` at `z`). The brief does
  not ask for it. It is `order_rat`'s argument with `regular K` in place of `s (s − 1) Γ_ℝ(s)`.
- Filing: `Vendor.lean`, `scripts/intake_modules.tsv`, `dag/backlog.tsv`, `dag/STATE.md` and `scripts/viewer.py`
  (`RH.RankCircuitsRH` needs an area). These are shared files, so the main session files them.
