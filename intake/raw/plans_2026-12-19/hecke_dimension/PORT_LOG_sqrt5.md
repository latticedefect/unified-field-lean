# Port log: width √5 (`RH.HeckeDimension.WidthSqrtFive`) and `ThetaZerosLattice` on our pin

## 1. `ThetaLeeYang.lean` (intake) → `Vendor/Whole/Nov12/P2Theta/ThetaZeroLatticeBase.lean`

Cut from `intake/raw/plans_2026-11-12/p2_theta/ThetaLeeYang.lean` (old lines 159–251, Steps 1 and 2), pasted
verbatim into the new tree module in the same namespace `RH.Thesis.ThetaLeeYang` (names unchanged):
`negShiftEquiv` (private), `negShiftEquiv_apply` (private), `term_neg_shift` (private),
`jacobiTheta₂_half_add_half_tau`, `jacobiTheta₂_add_int_left` (private), `jacobiTheta₂_zero_shift_tau` (private),
`jacobiTheta₂_zero_lattice`. All Mathlib-only (`Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable`).
In the new module the line `open scoped UpperHalfPlane` was dropped (namespace unknown under that single import;
nothing in the moved lines used it). `ThetaLeeYang.lean` now has `import Vendor.Whole.Nov12.P2Theta.ThetaZeroLatticeBase`
as its second line and a one-line comment where Steps 1–2 were. `lake build Vendor.Whole.Nov12.P2Theta.ThetaZeroLatticeBase`: ok.

## 2. `Vendor/Whole/Nov12/P2Theta/ThetaZerosLattice.lean` (each edit marked `-- PORT:`)

- `import ThetaLeeYang` → `import Vendor.Whole.Nov12.P2Theta.ThetaZeroLatticeBase` (the old import pulls the
  SpherePacking corpus; the file used only `jacobiTheta₂_zero_lattice` from it, now in the base module).
- `+ import Mathlib.Topology.Algebra.Module.Cardinality`: `Set.Countable.dense_compl` (used in `ratio_periodic`)
  lives there at our pin and was not in the import closure.
- `+ import Mathlib.MeasureTheory.Integral.DominatedConvergence`, `+ import Mathlib.Analysis.SpecialFunctions.Integrals.Basic`:
  for the new lemma below.
- New theorem `integral_jacobiTheta₂_eq_one (hτ : 0 < τ.im) : ∫ x in (0:ℝ)..1, jacobiTheta₂ (x : ℂ) τ = 1`
  (termwise integration, `MeasureTheory.integral_tsum_of_summable_integral_norm`; only `n = 0` survives,
  `integral_exp_mul_complex` + `Complex.exp_int_mul_two_pi_mul_I` for the others).
- In `jacobiTheta₂_eq_const_mul_thetaProd` the last step `(RH.Thesis.ThetaLeeYang.theta_half_periods ⟨τ, hτ⟩).1 h0`
  (`θ(0;τ) ≠ 0`, from SpherePacking) is replaced: if `c = F 0 = 0` then `θ(·;τ) ≡ 0` (from `hθ` and `hconst`),
  so the integral above would be `0`, contradiction. Statement unchanged.
- Nothing else changed; no declaration dropped. Deprecation warnings only (`finset_prod`, `push_neg`, `Set.mem_setOf_eq`).
  `lake build Vendor.Whole.Nov12.P2Theta.ThetaZerosLattice`: ok.

## 3. `Vendor/Whole/Dec19/HeckeDimension/WidthSqrtFive.lean`

Series: `twTerm a k r w m = e^{2πi(a + (km+r)w)}`, `twLog a k r w = Σ_m log(1 − twTerm)`;
`sfA x w = twLog x 1 1 w + twLog (−x) 1 1 w` (= `A_g` with `x = g/5`), `sfB r s w = twLog 0 5 r w + twLog 0 5 s w`
(`B_1 = sfB 1 4`, `B_2 = sfB 2 3`; the brief's `Σ_{m≥1} log(1 − Q^{5m−g})` reindexed to `Σ_{m≥0} log(1 − Q^{5m+5−g})`).

Proved (`lake build Vendor.Whole.Dec19.HeckeDimension.WidthSqrtFive`: ok, no errors, no warnings in this file):
- `thetaProd_neg`, `thetaProd_cross_S` (exchange law multiplied out, only `0 < Im t`), `thetaProd_ratio_S`
  (division form, with `P(t, z₂) ≠ 0`, `P(−1/t, z₂/t) ≠ 0`).
- `twLog` bounds, summability, holomorphy, `twLog_add_one`, `exp_twLog_add`, `conj_twLog`.
- `thetaProd_eps`: `P(5w, −r w + ½ + 5w/2) = exp(sfB r s w)` (`r + s = 5`).
- `thetaProd_kappa`: `P(s, x + ½ + s/2) = (1 − e^{−2πix}) exp(sfA x s)`.
- `one_add_zeta_inv`: `1 + e^{−2πi/5} = φ e^{−πi/5}`; `sqrtFive_exchange`:
  `φ e^{2πiw/5} exp B₁(w) exp A₂(s) = exp A₁(s) exp B₂(w)`, `s = −1/(5w)` (the constant `c = e^{−πi/5}` of the brief
  combines with `1 + ζ⁻¹ = φ e^{−πi/5}` into the real `φ`).
- `exp_sqrtFiveLogW`: `e^{U(w)} 5⁶ e^{20A₁(w)} e^{20A₂(s)} Δ(5w) = e^{20A₁(s)} e^{20A₂(w)} Δ(w)`;
  `exp_sqrtFiveLogW_S_mul`: `e^{U(−1/(5w))} e^{U(w)} = 1` (with `discriminant_S_smul` twice).
- `conj_sqrtFiveLogW` (real on the imaginary axis), `sqrtFiveLogW_iSqrtFive` (`U(i/√5) = 0`), `sqrtFiveLogW_S`
  (via `eq_zero_of_exp_eq_one`), `sqrtFiveLogW_add_one`, `norm_sqrtFiveLogW_le` (`C = |c₀| + 416`, exponent 2),
  `sqrtFiveConst_ne_zero'` (`x² = x + 1 ⇒ x²⁰ = 6765x + 4181 ≠ 5⁶`), `exists_sqrtFiveLogW_ne_zero` (at `Y i`,
  `Y = 1 + 208/|c₀|`).

The listed statements, exactly as in the brief, all proved: `sqrtFiveLog` (def, the formula inline with `sfA`/`sfB`/`logSum`),
`sqrtFiveForm`, `sqrtFiveLog_vadd`, `sqrtFiveLog_S`, `sqrtFiveLog_I`, `sqrtFiveConst_ne_zero`, `sqrtFiveForm_mem`,
`isWeightZeroForm_sqrtFive`, `hasWeightZeroForm_sqrtFive`, `not_finite_heckeSpace_zero_sqrtFive`.

## 4. Axioms (`AxiomsSqrtFive.lean`, output `axioms_sqrt_five.out`)

All six (`jacobiTheta₂_eq_const_mul_thetaProd`, `thetaProd_ratio_S`, `sqrtFiveLog_S`, `sqrtFiveConst_ne_zero`,
`hasWeightZeroForm_sqrtFive`, `not_finite_heckeSpace_zero_sqrtFive`): `[propext, Classical.choice, Quot.sound]`.
`sh scripts/forbidden-scan.sh`: `forbidden-scan: clean`.

## 5. Not done (outside the files this pass was allowed to touch)

`sh scripts/mk_roots.sh` not run: `Vendor.lean` does not yet import `Vendor.Whole.Nov12.P2Theta.ThetaZeroLatticeBase`,
`Vendor.Whole.Nov12.P2Theta.ThetaZerosLattice`, `Vendor.Whole.Dec19.HeckeDimension.WidthSqrtFive` (`Vendor.lean` carries
another session's uncommitted edits). Not filed: `dag/backlog.tsv`, `dag/STATE.md`, `scripts/intake_modules.tsv`,
`hecke_dimension/NOTES.md`, `p2_theta` notes. Nothing committed.
