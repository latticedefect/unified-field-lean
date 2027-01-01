# Found-table for `DeepLine/Zeros.lean` (zfin, zeroCount_holds, recip_bound)

| name | file | statement |
|---|---|---|
| `RH.NFExplicit.EntireOne` | Vendor/Whole/Dec26/NFExplicit/NFExplicitDefs.lean | `Differentiable ℂ g ∧ g 1 ≠ 0` |
| `RH.NFExplicit.zerosBox`, `zerosNear`, `countNear`, `zsumR` | same | `{ρ | g ρ = 0 ∧ 0 < re ∧ re < 1 ∧ |im| ≤ T}`, `… |im − t| ≤ 1`, `∑ᶠ ρ ∈ zerosNear g t, analyticOrderNatAt g ρ`, `∑ᶠ ρ ∈ zerosBox g T, m(ρ) f ρ` |
| `RH.NFExplicit.zerosBox_finite_of` | same | `EntireOne g → (zerosBox g T).Finite` |
| `RH.NFExplicit.zsumR_eq_of`, `countNear_eq_of` | same | the finsums as Finset sums |
| `RH.NFExplicit.fiber_bound_of` | same | zeros with `⌊|γ|⌋ = n ≥ 1` give `≤ (1/n)(countNear g (n+½) + countNear g (−(n+½)))` to `Σ m/|ρ|` |
| `RH.NFExplicit.recip_bound_explicit` | same | the template for the dyadic sum (its `hmain` is redone here with a count `a + b log(|t|+2)`, since the `log q` must not multiply `log² T`) |
| `RH.NFExplicit.zero_density` | Vendor/Whole/Dec26/NFExplicit/ZeroDensity.lean | `IsContinuation K g → ∃ C, ∀ t, countNear g t ≤ C log(|t| + 2)` (used at `K = ℚ`, `g = (s − 1)ζ`) |
| `RH.NFExplicit.IsContinuation` | NFExplicitDefs.lean | `Differentiable ℂ g ∧ g 1 ≠ 0 ∧ ∀ s, 1 < re s → g s = (s − 1) * dedekindZeta K s` |
| `RH.PrimesInAP.entireOne_L` | Vendor/Whole/Dec26/PrimesInAP/DirichletZeros.lean | `χ ≠ 1 → EntireOne (LFunction χ)` |
| `RH.PrimesInAP.zero_density_L` | same | `∃ C ≥ 0, ∀ Q χ, χ ≠ 1 → ∀ t, countNear (LFunction χ) t ≤ C log((Q + 1)(|t| + 2))` |
| `RH.DeepLine.grhChi` | Vendor/Whole/Dec31/DeepLine/Inputs.lean | primitive `χ`: `0 < re ρ < 1`, `L(χ, ρ) = 0 → re ρ = ½` |
| `RH.FormalConjectures.modulus_one_of_primitive_one` | Vendor/Whole/Dec29/FormalConjectures/Millennium.lean | `χ.IsPrimitive → χ = 1 → q = 1` (its 4-line proof is repeated, to keep the heavy import out) |
| `RH.OpenAIERH.dedekindZeta_rat` | Vendor/Whole/Dec12/OpenaiErh/ERHDoors.lean | `1 < re s → dedekindZeta ℚ s = riemannZeta s` |
| Mathlib `DirichletCharacter.LFunctionTrivChar₁`, `differentiable_LFunctionTrivChar₁`, `LFunctionTrivChar₁_apply_one_ne_zero` | Mathlib/NumberTheory/LSeries/DirichletContinuation.lean | `update ((s − 1) L(1, s)) 1 (∏(1 − p⁻¹))`, entire, nonzero at 1 |
| Mathlib `DirichletCharacter.LFunction_modOne_eq` | same | `LFunction χ = riemannZeta` for `χ` mod 1 |

Route: `G χ` = `LFunction χ` for `χ ≠ 1`, `LFunctionTrivChar₁ q` for `χ = 1`; `EntireOne (G χ)`; on the strip its zeros and orders are those of
`L(χ, ·)`, so `zerosIn χ t T ⊆ zerosBox (G χ) (|t| + T)` (zfin), `zsumR χ t 1 1 = countNear (G χ) t`, `zsumR χ 0 T f = NFExplicit.zsumR (G χ) T f`.
