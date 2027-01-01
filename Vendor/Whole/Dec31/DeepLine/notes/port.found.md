# DeepLine port: found-table (2026-12-31)

Sources: `intake/raw/plans_2026-11-22/hecke_touch/{ExplicitPull, ZeroSq, ZeroDist, SmoothedPsi, IntegralConv, PsiOne,
EulerLog, TwistedPsi, DeepEquiv, AlmostDeep}.lean` (0 sorry, built 2026-11-22 against Alpöge's tree, now absent).
Ported to `Vendor/Whole/Dec31/DeepLine/<SameName>.lean`, namespaces `RH.DeepLine.<Name>`.

| outside name used | files | replacement |
|---|---|---|
| `GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed` | ExplicitPull, SmoothedPsi, IntegralConv, AlmostDeep | hypothesis `hE : RH.DeepLine.ExplicitFormulaClosed` (`DeepLine/Inputs.lean`), threaded to every theorem that rests on it |
| `GlobalTheory.ExplicitFormulaRight.zfin` | all | `RH.DeepLine.zfin` (`DeepLine/Zeros.lean`) |
| `GlobalTheory.ExplicitFormulaRight.zsumR_eq` | all | `RH.DeepLine.zsumR_eq` (`DeepLine/Zeros.lean`) |
| `GlobalTheory.ExplicitFormulaRight.recip_bound` | ExplicitPull, SmoothedPsi | `RH.DeepLine.recip_bound` (`DeepLine/Zeros.lean`) |
| `GlobalTheory.Mem.An.zeroCount_holds` | ZeroSq, AlmostDeep | `RH.DeepLine.zeroCount_holds` (`DeepLine/Zeros.lean`) |
| `sum_indicator_le_zsumR` (Alpöge, `IwasawaDecomposition/SumIndicatorLeZsumR`) | ZeroSq, AlmostDeep | proved locally, `RH.DeepLine.ZeroSq.sum_indicator_le_zsumR` (finite sum of `zmult`·indicator ≤ `zsumR … 1`) |
| `GlobalTheory.Mem.An.zerosIn / zmult / zsum / zsumR` | all | Alpöge's definitions, built in the tree (`Ports/AlpogeRow0b`), through `DeepLine/Inputs.lean` |
| `Formalism.MainNotions.GlobalTheoryTheory.psi0`, `abelian₂` | all | the same, built (`Ports/AlpogeRow0b`, `RayPrimes`), through `Inputs.lean` |
| `RH.ExplicitPull.GRHChi`, `PsiLittleO` | all | `RH.DeepLine.GRHChi`, `RH.DeepLine.PsiLittleO` (`Inputs.lean`, same definitions) |
| `RH.AlpoClose.EveryCharacter` + `RH.GRHWire.grhChi_of_everyCharacter` | EulerLog, TwistedPsi, DeepEquiv, AlmostDeep | `RH.DeepLine.grhChi` (`Inputs.lean`, from `RH.FieldLines.Forms.primitiveDirichletLZerosOnLine`, i.e. `New.grh`); the `EveryCharacter` hypothesis is dropped |
| `UpperTheory.Top.VWin`, `RH.AlpoTopShape.everyCharacter_of_vWin_hyps`, `HypsAlt` (`*_of_vWin_hyps`) | EulerLog, TwistedPsi, DeepEquiv | dropped (GRH is a theorem) |
| `RH.GRHWire.*` (`psi_bound_of_everyCharacter`, `avgPsi_littleO_of_everyCharacter`, …) | (GRHWire, not ported) | unconditional corollaries written in ExplicitPull / SmoothedPsi (`psi_bound`, `avgPsi_littleO_primitive`) |
| `RH.StoppedHole` (import of AlmostDeep) | AlmostDeep | not needed: AlmostDeep uses no name of it; import dropped |
| `RH.FrontWave` | SmoothedPsi (docstring only) | no import needed (tree has `Vendor.Whole.Nov22.HeckeTouch.FrontWave`) |
| `open Formalism.BasicNotions GlobalTheory.Fc` | EulerLog, TwistedPsi, DeepEquiv | opens only; kept where the namespace exists in the built port, dropped otherwise |
| Mathlib (`sum_mul_eq_sub_integral_mul₁`, …) | — | Mathlib at the pin |

## 2026-12-31, second pass: the chain on the quarter-line explicit formula

`ExplicitFormulaClosed` is no longer used by the chain. The three entry points (`ExplicitPull.psi_grh_bound`,
`SmoothedPsi.window_formula`, `IntegralConv.window_step`) take `hE : RH.DeepLine.ExplicitFormulaQuarter` (`DeepLine/Quarter.lean`,
error `C (u log²(quT)/T + u^{1/4} log²(quT))`), and every headline theorem has an unconditional form on
`RH.DeepLine.explicitFormulaQuarter`; the `hE` forms are named `<name>_of_quarter`. Changed right-hand sides: `window_formula`
`C x^{1/4} log²(2qx²)`; `avgPsi_grh_bound` and `avgPsi_bound` `C √x (log(3q) + 1)²`; `err_pointwise` `u^{−9/8}`; `window_step`,
`windows_glue`, `Jint_tendsto` exponent `−1/8` in place of `−1/4`; `block_eventually` on `X^{1/4} log²(2qX²)`.
`psi_grh_bound`, `psi_bound` keep their right-hand side word for word.
