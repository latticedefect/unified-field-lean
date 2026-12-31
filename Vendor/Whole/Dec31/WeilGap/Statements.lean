import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.Def_RH_Thesis_WeilForm

/-!
# WeilGap: the statements

Tom, 2026-12-31: "Build the gap". The paper proof is `PROOF.md` in this folder.

The Weil form `W_x` at level `x` is a form on windows supported in the box `[−L, L]`, `L = log x / 2`. Its bottom over
unit windows is `RH.GroundExists.bottom x`. This folder proves: the bottom is `≥ 0` at every level (`ZeroSide`), it tends
to `0` as the box grows (`Massless`), and it is `> 0` in every box (`Gap`), with the count of distinct ordinates (`Distinct`).

The form sees only the values `ĝ(γ)` at the ordinates `γ` of the zeros, never their multiplicities, so what gaps a box
is the number of **distinct** ordinates.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeilGap

/-- The ordinates of the zeros of `ζ` on the critical line above the axis: `γ > 0` with `ζ(½ + iγ) = 0`, each once. -/
def Ordinates : Set ℝ := {γ : ℝ | 0 < γ ∧ riemannZeta (1 / 2 + (γ : ℂ) * Complex.I) = 0}

/-- **The distinct ordinates are more than linear in number**: for every `D` there is `T₀` with at least `D·T` distinct
ordinates in `(0, T]` for every `T ≥ T₀`. Proved in `Distinct.lean` (`ordinatesSuperlinear`) from Zeta23's Theorem A
(`Zeta23.thmA0`: at least `(2/3 − ε) N(T, 2T)` distinct zeros on the line) and Riemann–von Mangoldt; in print it is
Selberg (1942), Levinson (1974), Conrey (1989).

The count with multiplicity alone does not give it: multiplicities up to `A log T` would leave a linear count. -/
def OrdinatesSuperlinear : Prop :=
  ∀ D : ℝ, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → D * T ≤ ((Ordinates ∩ Set.Ioc 0 T).ncard : ℝ)

end RH.WeilGap
