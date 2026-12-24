# A necessary boundary cost for failed Wilson contraction

Track A, local proof record. Based on the [single-row theorem](FRONT.md) and the November YM checkout at 4b716a3c. The five source files and the typed audit are listed in [binary-modules.sha256](binary-modules.sha256). BLCheck was an intermediate development file and is excluded.

## What was proved

Work on the actual pinned SU(2) Wilson measure, with real coupling β, periodic side n h, n ≥ 8, h ≥ 11. Take neighboring masks in cyclic order j then i, with ¬Apart i j, and freeze the exterior of their union S. The sign test at that exterior is

    2 E[XY] ≤ (15/34) (E[X²]+E[Y²]).

The continuous real probes have the two opposing spatial rim supports. The earlier probe is centered and invariant under gauge transformations fixing the links outside the earlier mask. The necessity proof requires no extra centering or invariance of the other probe. The original two-sided assumptions suffice in both orientations.

**[Main implication](BLResidual.lean#L472).** Write d = h − 3. Strict failure forces two events P and R obtained by thresholding consecutive exact conditional predictors on adjacent spatial rows using the same direction. With μ the pinned law and ν = μ ⊗ μ, put D = (P ∩ R) × (Pᶜ ∩ Rᶜ). The statements are invariant under normalizing the measure. Then

    0 < μ(P) ≤ μ(Ω)/2,
    μ(P Δ R) < √(8/d) μ(P),    ν(D) > 0.

A separating set T of links determines P and its complement of links determines R. Such T exists, since the earlier spatial row works. Let F_T be half the log of the ratio of the joint Wilson density before and after exchanging the fields on T. For **every** such T the same event D satisfies

    Eν[exp(−2 F_T) | D] < 8/d,
    2 Eν[F_T | D] > log(d/8),
    4 |β| |∂T| > log(d/8).

Here ∂T counts the plaquettes crossing T. The exact F_T is the signed boundary sum of the original pair action, by R35.Cut.field_boundary. The Lean theorem multiplies through by the positive mass of D. When h = 11 the logarithm is zero and the strict sign still holds.

**Derivation.**

1. For real continuous U,V on the same compact space with a finite measure and ∫ U = 0, suppose a strict upper or lower threshold event of U of mass at most half incurs at least δ times its mass in disagreement with any corresponding threshold of V. Put 0 ≤ t < 1. After shifting by a median, split into positive and negative parts. [Layer cake](BLCuts.lean#L39) integrates the disagreement between thresholds of each squared part and the corresponding part of V scaled by 1−t². Atoms at the median require no splitting. The two square remainders (1∓t)(x−(1±t)y)² imply

       t |x² − (1−t²)y²| ≤ t²x² + (1−t²)(x−y)².

   Summing the parts and removing the common shift gives [r ∫ U² ≤ ∫ (U−V)²](BLLoss.lean#L68) whenever 0 ≤ r and r(1−t²) ≤ t(δ−t). For δ=1/2 and t=1/4, r=1/15 works. With that hypothesis on every one of 24 scheduled intervals the sign test follows by (14/15)^24 ≤ (15/34)². [The product criterion](BLResidual.lean#L24) keeps the schedules ahead of the probes. The gain hypothesis is unproved.

2. The [replacement-field density](BLWilson.lean#L25) gives exactly the previously checked Wilson integrals. Conditional predictors Q have T(Q_i Q_j) = T(Q_j²) for i ≤ j, so squared distance equals energy loss. For t=δ/2, r=δ²/4 works when δ ∈ [0,1]. [Summing the losses](BLResidual.lean#L134) contradicts the single-row obstruction when Σ δ_i² ≥ −4 log((15/34)²). Consecutive rows and δ_i = √(8/d) meet this threshold. This is the logarithmic criterion, distinct from the sharper 24-interval product calculation.

3. A [Haar-preserving change](BLWilson.lean#L76) that fixes just the predicted bit transports at most μ(P Δ R) mass across P when each crossing is weighted by the smaller endpoint Wilson density. The same P,R work for all such maps. No action invariance or invertibility is assumed.

4. For independent replicas with the same pin, a separating exchange maps the ordered correct cells (11,00) onto (01,10). The pinned splice commutes with the exchange. [Changing variables in product Haar](BLResidual.lean#L332) proves

       ∫_D exp(−2 F_T) dν = μ(R ∖ P) μ(P ∖ R).

   In particular changing the separating sheet leaves this entire moment unchanged. Write a = μ(P), c = μ(Pᶜ), e = μ(P ∖ R), f = μ(R ∖ P). From a ≤ c and e+f < δa we get (2−δ)² ef < δ²(a−e)(c−f) by [elementary inequalities](BLResidual.lean#L284). The right-hand product (a−e)(c−f) is ν(D). This gives the moment estimate, then [the tangent bound](BLResidual.lean#L363) exp(log(d/8)−2F_T) ≥ 1+log(d/8)−2F_T gives the signed mean. The field cap supplies the final size test.

**Evidence.** The local checker uses Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, and the same offline, single-threaded runner as the preceding checkpoint. [Audit](BLAudit.lean) · [replay output](binary-replay.txt) · [runner](binary_replay.py). Manifest SHA-256 96541c8d96952b995f2ddcd4eb0deb430b3cf18f375c4480f93c8df035703ea2. All five modules passed kernel replay. All five typed applications passed. The only axioms reported were propext, Classical.choice and Quot.sound. The audit checks 38 new theorems or instances and 15 supporting declarations. Independent source review checked the ordering, signs, quantifiers and the existence of a separating set. Reproduction requires the local pinned prerequisite tree and cache. From the November project root the command is

    python3 -B scratch/codex/r36-wilson-blocks-2026-12-14/binary_replay.py --cache "$YM_PREREQUISITES" --session "$SESSION_ID" --expect-sources 96541c8d96952b995f2ddcd4eb0deb430b3cf18f375c4480f93c8df035703ea2

Read-only ASTERISM evidence is separate from the local audit. The public graph labels the following records as locally verified in its Lean 4.34.1 environment, with propext, Classical.choice and Quot.sound. In particular the layer-cake formula requires an integrable real function nonnegative almost everywhere. The first exact typed application checks it under the project pin. Accepted community queries for Cheeger, conductance, layer cake, measure preserving and coupling returned no matches.

- [MeasureTheory.Integrable.integral_eq_integral_meas_lt](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Layercake.lean) `checked:f45d1e92487b5778ef6efe830db15251aad963eff1330addcfc8ea207443d447`
- [MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Lebesgue/Map.lean) `checked:99d38a3d8ae70b704c346e80494eef4834d5747b5b1fedae6b77c9a7a21b0573`
- [MeasureTheory.withDensity_mono](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Measure/WithDensity.lean) `checked:d7ae7bde128b9fdada533c2228b70e455790e91214841b4918eb7976b95e25cb`
- [MeasureTheory.prod_withDensity](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Measure/WithDensity.lean) `checked:cef776d583b8c3c01e701c193de0d65cf49db1966c896b05f2397dc94c6eeaa1`
- [MeasureTheory.Measure.prod_prod](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Measure/Prod.lean) `checked:8409f69bc6278ecbb1dc52143622e01849ecdc65abe5895d72591652008495e5`
- [MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Measure/HasOuterApproxClosed.lean) `checked:6ef97d2b1e47d5ce00bcefeb65cabd8e3214c9339b737464e4c801d6899bd0e4`
- [setIntegral_withDensity_eq_setIntegral_toReal_smul](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean) `checked:d97d50cc4eb22c0609b925e09e6c309734bf633635a189c3a9a9a9ffa2bec19c`
- [Real.add_one_le_exp](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Complex/Exponential.lean) `checked:902e8bc68d554eb12a3a02c1e4d78edf7efe0663a38d4abec3966a41fe11b75b`
- [Real.exp_one_gt_d9](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Complex/ExponentialBounds.lean) `checked:04b600c3184d4a78d497cd3471b737aad79e6ef52dfe97bed14706fe60751d28`

## Which previously open hypothesis this removes

A violation of the original signed estimate provably yields positive-mass binary events on distinct adjacent rows that exhibit the same obstruction on every separating sheet. This replaces an unproved passage from arbitrary continuous real tests to rare-event tests. The proof keeps both signs, the entire Wilson action and the pin. Counting sheets as independent improvements to the exponential moment is ruled out.

## What remains unproved

The events may be extremely rare. No uniform lower bound on threshold disagreement or the conditional exponential moment has been proved. The size inequality weakens as |β| or the number of crossing faces grows. [The volume-first decay theorem](BLResidual.lean#L109) still requires the eventual cut criterion, localization, variance and zero-time bounds. Physical contraction, continuum construction, reconstruction and the full mass gap are open.

## Next smallest decisive question

Can an event pair arising from the **same predictor sequence** force the normalized exchange moment below 8/(h−3) on every separating set? A useful estimate must control the rare conditioned cells uniformly in volume and then refinement. Test coordinated exchanges that use the preserved binary labels, tracking endpoint overlap. Favor evidence that distinguishes the actual predictors from arbitrary local binary events. Repeated application of the same cut identity cannot supply a gain.
