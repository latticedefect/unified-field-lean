# Field Weil positivity at every level from GRH for χ₋₄, χ₋₃, χ₅ (stitch review candidate R1-16, 2026-12-24)

Brief: `intake/raw/plans_2026-12-23/stitch_review/briefs/rh_field_weil.json` (one candidate, R1-16, verdict keep). The Lean
is in `Vendor/Whole/Dec24/FieldWeilLevels/`, eight modules, all under `RH.FieldWeilLevels`. Each was checked with
`lake env lean` and built with `lake build Vendor.Whole.Dec24.FieldWeilLevels.<File>`. `Axioms.lean` here prints the axioms
of all 257 theorems of the eight modules. Its output is `axioms.out`: every one is on `[propext, Classical.choice, Quot.sound]`.
There is no `sorry`, and `sh scripts/forbidden-scan.sh` is clean.

## What was proved

`PFLevelK x`, `PFLevelE x` and `PFLevelG x` hold at every level `x > 1`, with no condition on the pole moment
(`RH.FieldWeilLevels.pfLevelK`, `pfLevelE`, `pfLevelG`). The `ζ` half is `RH.EFBridge.stability_of_rh_copy` applied to
`RH.Hub.mathlibRH_imp_thesisRH RH.riemann_hypothesis`, as the checker's correction (1) says. The character half needed new
mathematics: the explicit formula of `L(s, χ)` on windows. It is proved here for every real primitive character with root
number 1, and then specialised to χ₋₄, χ₋₃ and χ₅.

The checker's note (2) is settled. Nothing in the tree had shown that `weilFormChi` is the explicit-formula sum. Now
`weilFormChi_eq_weilFormL` followed by `explicit_formula_chi4` gives `weilFormChi x g = Σ_ρ m_ρ Re Z_g(ρ)`, summed over the
zeros of the completed `L(s, χ₋₄)` and absolutely convergent. So the normalisation of `archKernelChi` and `primeCombChi`
(odd sector `ψ(¾ + iτ/2)`, conductor `log 4`, comb `Λ(n)χ₋₄(n)`) is the right one. The same holds for `weilFormChi3`
(odd, `log 3`) and `weilFormChi5` (even, `ψ(¼ + iτ/2)`, `log 5`).

## Modules

| module | content | theorems |
|---|---|---|
| `WindowA` | the parts of the thesis explicit formula that do not read `ξ`, ported: autocorrelation, Weierstrass/digamma series, `zeroTransform`, `mellinWindow`, `Γℝ′/Γℝ`, window decay, vertical Fourier inversion | 34 |
| `WindowB` | the rest of the `ξ`-free part: majorant integrals for `1/(s−ρ)`, half-line Mellin roots, line shift, digamma growth on strips, `Γℝ` conjugation | 45 |
| `Hadamard` | class `Xi.ZeroData Ξ` and the thesis's Hadamard layer with `ξ` replaced by any such `Ξ` | 78 |
| `ZeroSide` | zero-side swap, reflection `ρ ↦ 1 − ρ`, the constant `B`, the zero-line collapse, for any `ZeroData Ξ` | 11 |
| `Formula` | class `Formula.RightLine Ξ a κ c` and the explicit formula on windows for `Ξ` (new) | 17 |
| `LChi` | the completed `L` of a real primitive character has the shape of `ξ`: growth, functional equation, strip, right-line form (new) | 28 |
| `Levels` | the specialisations to χ₋₄, χ₋₃, χ₅, Weil positivity from GRH, `PFLevelK/E/G` (new) | 35 |
| `Doors` | the three field doors applied, and `RH.WCK.ExplicitFormulaChi` proved (new) | 9 |

`WindowA`, `WindowB`, `Hadamard` and `ZeroSide` are a port of the private helpers of `Vendor/Whole/Nov05/EFBridge.lean`,
which is the thesis's `explicit_formula_windows_weighted` chain, made by a script (in this session's scratchpad; it is not
part of the record).
- Declarations that do not read `ξ` are copied verbatim, with `private` removed and the namespaces `RH.Thesis.X` renamed
  `RH.FieldWeilLevels.X`.
- Declarations that read `ξ` have `ξ` replaced by a parameter `Ξ : ℂ → ℂ` with `[Xi.ZeroData Ξ]`. That is: `Ξ` entire,
  `Ξ 0 = ½`, `Ξ (1 − s) = Ξ s`, every zero in `0 < Re s < 1`, and `‖Ξ s‖ ≤ exp(C‖s‖ log‖s‖)` for `‖s‖ ≥ 2`. Every use of a
  `Ξ`-lemma takes `Ξ` explicitly.
- Hand edits: seven spots where the thesis used `xi_zero_iff`, `xi_eq_completed` or `completedRiemannZeta` now use
  `Xi.xi_strip`, and the pole terms of `ζ` are not ported.
- The docstrings of the ported declarations are the thesis's own text. In the code `ξ` became `Ξ`, but the docstrings still
  name `ξ`. Three stale "REMAINING/STATUS" paragraphs and one "frozen" phrase were taken out.

## The theorems, what each states and what it joins

### `RH.FieldWeilLevels.Formula`: the explicit formula for `Ξ`
- `RightLine Ξ a κ c` (class): for `Re s > 1`, `Ξ′/Ξ(s) = κ + Γℝ′/Γℝ(s + a) − Σ_n c(n) n^{−s}`, with `a ≥ 0` and
  `|c(n)| ≤ Λ(n)`.
- `archFun a κ z = κ + Γℝ′/Γℝ(z + a)`. Lemmas: `logDeriv_Gammaℝ_differentiableAt`, `archFun_differentiableAt`,
  `archFun_growth` (`≤ C(1 + |τ|)` on `½ ≤ σ ≤ b`), `archFun_conj`.
- `archLineA_eq`: `∫ Z_g(1+ε+iτ)·archFun(1+ε+iτ) dτ = ∫₀^∞ ĝ(τ)² · 2 Re archFun(½+iτ) dτ`. This is the thesis's
  `archLine_eq_archBlock` with the shift `a` and the constant `κ`. It joins `lineShift_of_differentiable`,
  `mellinWindow_decay_uniform` and `logDeriv_Gammaℝ_conj`.
- `combC_summable`, `rightLine_eq_combC` and `comb_tsum_eq_combC`: on `Re = 1 + ε`, the window transform against
  `Σ c(n) n^{−s}` is `2π Σ_{n ≤ x} c(n) n^{−½} A_g(log n)` (`combC c x g`). This is the thesis's `rightLine_eq_comb` with
  the comb twisted by `c`.
- `driver_pieces_integrable`, `driver_line_split`, `driver_integrable`.
- `driver_eq_rightLine`: `driver Ξ g (1+ε) = archLineA − 2π combC`.
- `driver_split_zeroLine`: the driver is `B·I₀ + Σ_ρ m_ρ·perZeroIntegral` (Hadamard plus the swap).
- `driver_eq_piZeroSum`: `driver = π Σ_ρ m_ρ Z_g(ρ)`. This joins `Xi.logDeriv_xi_eq_add_tsum Ξ` and
  `Assembly.zeroLine_collapse Ξ`.
- `weilFormL a κ c x g := (1/π)∫₀^∞ ĝ² · 2 Re archFun(½+iτ) − 2 combC c x g`.
- **`explicit_formula`**: on every window at every level `x > 1`, `Σ_ρ m_ρ Re Z_g(ρ)` is summable and equals
  `weilFormL a κ c x g`, the sum running over the zeros of `Ξ` with multiplicity `xiDivisor Ξ`.
- `zeroTransform_re_nonneg_of_line`: `Re ρ = ½ ⇒ Re Z_g(ρ) = ĝ(Im ρ)² ≥ 0`.
- **`weil_nonneg_of_line`**: if every zero of `Ξ` has `Re = ½`, then `weilFormL a κ c x g ≥ 0` on every window at every
  level `x > 1`.

### `RH.FieldWeilLevels.LChi`: the completed `L(s, χ)` is an instance
- `mellin_bounded_strip`: if the Mellin integral of `φ` converges everywhere, then `mellin φ` is bounded on every strip
  `α ≤ Re s ≤ β`.
- `completedHurwitzZetaEven₀_bounded` and `completedHurwitzZetaOdd_bounded`: Mathlib's FE pairs `hurwitzEvenFEPair` (through
  `f_modif`, `isStrongFEPair_toStrongFEPair`) and `hurwitzOddFEPair` (`isStrong_hurwitzOddFEPair`).
- `completedL_eq₀`: for `χ ≠ 1`, `Λ(s, χ) = completedLFunction₀ χ s`.
- `completedL_bounded_strip`: `Λ(s, χ)` is bounded on vertical strips.
- `norm_LFunction_le`: `‖L(s, χ)‖ ≤ 2` on `Re s ≥ 2`, via `hasSum_zeta_two`.
- Gamma bounds, taken from the thesis's `xi_growth`: `factorial_le_pow`, `gamma_le_one_of_mem`, `gamma_real_le`,
  `norm_gamma_le` (`‖Γ z‖ ≤ Γ(Re z)`), `norm_Gammaℝ_le`.
- `RealPrim χ` (structure): `χ ≠ 1`, primitive, `χ⁻¹ = χ`, root number `1`.
- `Fχ χ s = e^{(½ log N)s} Λ(s, χ)`. Lemmas:
  - `Fχ_one_sub`, from Mathlib's `IsPrimitive.completedLFunction_one_sub`;
  - `differentiable_Fχ`;
  - `completedL_ne_zero_of_one_le_re`;
  - `Fχ_eq_zero_iff`;
  - `Fχ_strip`;
  - `Fχ_zero_ne`;
  - `gammaFactor_shift`;
  - `Fχ_growth_right` (on `Re ≥ 2`) and `Fχ_growth` (order one everywhere).
- `Ξχ χ = Fχ χ/(2 Fχ χ 0)`.
  - **`zeroData`**: `RealPrim χ → ZeroData (Ξχ χ)`.
- `cχ χ n = Λ(n) Re χ(n)`.
  - **`rightLine`**: for a real character of parity `a`, `RightLine (Ξχ χ) a (½ log N) (cχ χ)`. It uses Mathlib's
    `LSeries_twist_vonMangoldt_eq`, `LFunction_eq_completed_div_gammaFactor`, `Even/Odd.gammaFactor_def` and the tree's
    `ArchWeld.differentiableAt_Gammaℝ`.

### `RH.FieldWeilLevels` (`Levels`): χ₋₄, χ₋₃, χ₅
- `LFunction_eq_zero_of_Ξχ` and **`Ξχ_zero_on_line`**: GRH for `χ` in the strip puts every zero of `Ξχ χ` on `Re = ½`.
- `explicit_formula_chi` and **`weilFormL_nonneg_of_grh`**: the explicit formula and the positivity for any `RealPrim χ`.
- `two_re_archFun`: `2 Re(κ + Γℝ′/Γℝ(½+iτ+a)) = Re ψ((½+a)/2 + iτ/2) − log π + 2κ`. `combC_eq`.
- χ₋₄ (`RH.Plans.DedekindGaussian.chiC`).
  - `realPrim_chiC` uses the tree's `RH.WCK.chiC_ne_one` and `RH.CyclotomicStitch.FE.chiC_isPrimitive`, `chiC_inv`,
    `rootNumber_chiC`.
  - Then `chiC_re`, `chiC_real` and `chiC_gammaFactor`.
  - **`weilFormChi_eq_weilFormL`**: `weilFormChi x g = weilFormL 1 (½ log 4) (cχ chiC) x g`.
  - **`explicit_formula_chi4`**: `weilFormChi x g = Σ_ρ m_ρ Re Z_g(ρ)` over the zeros of `Λ(s, χ₋₄)`, absolutely convergent.
  - **`weilFormChi_nonneg`**: `0 ≤ weilFormChi x g` on every window at every level `x > 1`. Its GRH input is
    `RH.FieldLines.Gaussian.grhChi4`.
  - `weilForm_nonneg`: `ζ`'s form, from `RH.EFBridge.stability_of_rh_copy`.
  - **`pfLevelK x (hx : 1 < x) : PFLevelK x`**.
- χ₋₃ (`RH.PhotonSector.chiNeg3`).
  - `chiNeg3_inv` comes from `quadraticChar_isQuadratic`. `realPrim_chiNeg3` uses `RH.PhotonSector.chiNeg3_ne_one`,
    `RH.CyclotomicStitch.FE.isPrimitive_of_ne_one` and `gaussSign_three`.
  - Then `chiNeg3_re` and `chiNeg3_real` (from `RH.EisCriterion.chi3_ofReal`), and `chiNeg3_odd`.
  - **`weilFormChi3_eq_weilFormL`** and **`explicit_formula_chi3`**.
  - **`weilFormChi3_nonneg`**, with GRH from `RH.FieldLines.Eisenstein.grhChi3`.
  - **`pfLevelE x (hx : 1 < x) : PFLevelE x`**.
- χ₅ (`RH.Golden.chi5`).
  - `chi5_inv`. `realPrim_chi5` uses `RH.Golden.chi5_ne_one` and `gaussSign_five`.
  - `chi5_re`, `chi5_real` (from `RH.Bootstrap.GoldenChain.chi5v_ofReal`), `chi5_even`.
  - **`weilFormChi5_eq_weilFormL`** and **`explicit_formula_chi5`**.
  - **`weilFormChi5_nonneg`**, with GRH from `RH.FieldLines.Golden.grhChi5`.
  - **`pfLevelG x (hx : 1 < x) : PFLevelG x`**.

### `RH.FieldWeilLevels` (`Doors`): the doors these feed
- `dedekindGaussian_ne_zero_levels` and `riemannHypothesis_qi_levels` apply `RH.QiCriterion.dedekindGaussian_ne_zero_of_pfLevelK`
  and `riemannHypothesis_of_pfLevelK` to `pfLevelK`.
- `leta0_ne_zero_levels` and `riemannHypothesis_photon_levels` apply `RH.EisCriterion.leta0_ne_zero_of_pfLevelE` and
  `riemannHypothesis_of_pfLevelE` to `pfLevelE`.
- `goldenRH_levels` and `riemannHypothesis_golden_levels` apply `RH.Bootstrap.GoldenChain.goldenRH_of_pfLevelG` and
  `riemannHypothesis_of_pfLevelG_levels` to `pfLevelG`.
- **`explicitFormulaChi : RH.WCK.ExplicitFormulaChi`**. This is the `ℚ(i)` route's named hypothesis
  (`Vendor/Nov12/ChiZeroFamily.lean`), now a theorem. It uses:
  - `lZerosEquiv`, from `RH.WCK.LZeros` to `XiZeros (Ξχ chiC)`;
  - `xiDivisor_chiC`, which says `xiDivisor = RH.WCK.lDivisor`;
  - `RH.WCK.zeroTransformK = zeroTransform`, which holds by `rfl`.
- `chiZeroFamily := RH.WCK.chiZeroFamily_of_explicitFormulaChi explicitFormulaChi`.

How these sit on the record: `pfLevelK/E/G` use RH (for the `ζ` half) and GRH for the character, and both are proved in
the tree. The doors in `Doors` then give RH again. So they close the three level-chain doors on the record; they are not a
new proof of RH. What is new is the explicit formula for `L(s, χ)` on windows. With it, Weil positivity of the field forms
at every level is equivalent to GRH for the character, given RH: this file proves one direction, and `WeilCriterionK/E/G`
are the other.

## Not built, and why

- No commit, and `Vendor.lean` is not changed (`sh scripts/mk_roots.sh` was not run). The working tree's `Vendor.lean`
  carries other sessions' uncommitted edits, and this step was asked to build the modules, not to file them. Also not
  written, for the same reason: the `dag/STATE.md` row, the `dag/backlog.tsv` row, the `scripts/intake_modules.tsv` rows
  and the viewer area for `RH.FieldWeilLevels` in `scripts/viewer.py`.
- `RH.WCK.weilCriterionK_of_explicitFormulaChi` (`Vendor/Whole/Nov12/WeilCriterionK/WeilCriterionK.lean`) is not applied.
  That module imports `RHWindow.PhotonFree`, which is not in the built tree. `WeilCriterionK` is proved anyway, by
  `RH.QiCriterion.weilCriterionK`.
- `PFLevelK/E/G x` for `x ≤ 1` is not stated. The doors take `x > 1`, and so does the candidate.
- The explicit formula of `ζ_{ℚ(i)}` (`weilFormK` as one sum over the zeros of `ξ · Λ(χ₋₄)`) is not stated as a single
  theorem. It is the sum of the thesis's formula for `weilForm` (private in `EFBridge`) and `explicit_formula_chi4`.
- The ported docstrings still name `ξ`, as described under Modules.
