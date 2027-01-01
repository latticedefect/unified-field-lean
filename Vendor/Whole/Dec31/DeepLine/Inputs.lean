import Mathlib
import Development.AbelianVarietyTheory.Definitions.Foundations.RayPrimes
import Formalism.SharpRestriction.GlobalSchurBounds.GeneralLinearActions.FiltrationCocycleLiftCriterion
import Vendor.Whole.Dec24.FieldLines.GrhForms

/-!
# DeepLine: the one named input, and GRH in the strip

Deep RH on the critical line for a primitive Dirichlet character `χ` is Conrad's condition: `ψ₀(χ, u) = o(√u log u)`. The
record's November files (`intake/raw/plans_2026-11-22/hecke_touch`) reduced it, proved its smoothed form, and proved it
outside a set of finite logarithmic measure; they rested on five results of Levent Alpöge's tree (certified 2026-11-21) that
are no longer on disk. This folder rebuilds them on his definitions, which the tree has built (`Ports/AlpogeRow0b`):
`GlobalTheory.Mem.An.zerosIn`, `zmult`, `zsum`, `zsumR` and `Formalism.MainNotions.GlobalTheoryTheory.psi0`.

* **`ExplicitFormulaClosed`**: Alpöge's `GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed`, word for word
  (`lean/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitFormulaClosed.lean`, tamnd/riemann-lean
  @54f24d40): the truncated explicit formula for `ψ₀(χ, u)` with the zeros up to height `T`, for every primitive `χ`. It is
  the one named input of the folder; the other four results the November files used (finiteness of the zeros in a window,
  the finsum as a finite sum, the unit-window count, the reciprocal sum) are proved here from the tree (`Zeros`).
* **`grhChi`**: every zero of the strip is on the line, for every primitive `χ`: the tree's GRH
  (`RH.FieldLines.Forms.primitiveDirichletLZerosOnLine`, from `New.grh`). The November files carried it as a hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepLine

open GlobalTheory.Mem.An

/-- **Alpöge's truncated explicit formula** (`GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed`, his statement
word for word): one `C` for every primitive `χ` mod `q` and every `2 ≤ T ≤ u`,
`‖ψ₀(χ, u) + Σ_{|γ| ≤ T} u^ρ/ρ‖ ≤ C (u log²(quT)/T + log(qu) + Σ_{|γ| ≤ 1} 1/|ρ|)`, the zeros counted with multiplicity. -/
def ExplicitFormulaClosed : Prop :=
  ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ u T : ℝ, 2 ≤ T → T ≤ u →
    ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
      C * (u * Real.log (q * u * T) ^ 2 / T + Real.log (q * u) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖))

/-- **GRH for `χ`** (the November files' `RH.ExplicitPull.GRHChi`): every zero of `L(s, χ)` with `0 < Re s < 1` has
`Re s = ½`. -/
def GRHChi {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2

/-- **Deep RH for `χ` at the centre, Conrad's form** (the November files' `RH.ExplicitPull.PsiLittleO`):
`ψ₀(χ, u) / (√u log u) → 0`. -/
def PsiLittleO {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  Filter.Tendsto
    (fun u : ℝ => ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ / (Real.sqrt u * Real.log u))
    Filter.atTop (nhds 0)

/-- **GRH in the strip for every primitive `χ`**: the tree's `primitiveDirichletLZerosOnLine` (from `New.grh`). -/
theorem grhChi {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) : GRHChi χ :=
  fun ρ h0 h1 hz => RH.FieldLines.Forms.primitiveDirichletLZerosOnLine q χ hχ ρ h0 h1 hz

end RH.DeepLine
