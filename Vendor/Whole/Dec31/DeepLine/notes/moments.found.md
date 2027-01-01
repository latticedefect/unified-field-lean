# Moments.lean — found table (2026-12-31)

Tree:
- `RH.DeepLine.AlmostDeep.block_sq_le hE χ hχ hG` — `∃ C X₀, 2 ≤ X₀ ∧ ∀ X ≥ X₀, IntervalIntegrable (‖ψ₀‖²/u²) X 2X ∧ ∫_X^{2X} ≤ C` (Cramér's mean square on a dyadic block). Used for `moment_one_le`.
- `RH.DeepLine.AlmostDeep.ae_block_le` — its proof is the template for Bochner → lintegral (`Ioc_ae_eq_Icc`, `ofReal_integral_eq_lintegral_ofReal`).
- `RH.DeepLine.explicitFormulaQuarter` (Quarter.lean:454), `RH.DeepLine.grhChi` (Inputs.lean) — inputs to `block_sq_le`.
- `RH.DeepLine.TwistedPsi.psi0_measurable` — measurability of ψ₀ (unfold of `psi0` gives `vonMangoldt`, see `psi0t_eq`).
- `RH.DeepLine.PsiLittleO`, `RH.DeepLine.DeepEquiv.DeepRHPrimitive` — targets.
- Perron.lean:316/542 — `ArithmeticFunction.vonMangoldt_le_log` usage pattern.

Mathlib:
- `ArithmeticFunction.vonMangoldt_le_log`, `DirichletCharacter.norm_le_one`, `Finset.sum_Ioc_consecutive`, `Nat.card_Ioc`,
  `Nat.floor_le`, `Nat.lt_floor_add_one`, `Nat.floor_mono`.
- `lintegral_mono_set`, `lintegral_mono_ae`, `ae_restrict_of_forall_mem`, `setLIntegral_const`, `Real.volume_Icc`,
  `lintegral_union_le`, `setLIntegral_congr` + `Ioc_ae_eq_Icc`, `ofReal_integral_eq_lintegral_ofReal`.
- `Real.exp_one_pow`, `Nat.lt_two_pow_self`, `le_self_pow₀`, `pow_le_pow_left₀`, `abs_pow`.
- `Real.tendsto_log_atTop`, sqrt tends to ∞, `tendsto_nat_floor_atTop`, `Metric.tendsto_nhds`.

Nothing in the tree already proves moment bounds, slow variation of ψ₀ or the moment → pointwise step (grep `moment`, `slow_variation`).
