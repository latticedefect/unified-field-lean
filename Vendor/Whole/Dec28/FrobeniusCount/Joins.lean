import Vendor.Whole.Dec28.FrobeniusCount.FixedPoints
import Vendor.Whole.Dec27.CMTorus.HodgeTateJoins

/-!
# The Galois Frobenius with the point-count trace

With `t = a_p` (`frobeniusTrace_eq_traceOfFrobenius`) the statements of `RH.FreyStitch.LAdicTrace` and
`RH.CMTorus.HodgeRing` (`HodgeTateJoins`) about the degree trace `t` hold with the FLT tree's `traceOfFrobenius`:
* `frobenius_charPoly_ap`: `π² − a_p π + p = 0` on `W(k)`;
* `frobenius_quadratic_tate_ap`: `σ² − a_p σ + p = 0` on the Tate module;
* `galois_companion_ap`: on `E[ℓ]`, where Frobenius is not a scalar, a basis with `Frob b₀ = b₁`,
  `Frob b₁ = −p b₀ + a_p b₁`: the model's Frobenius `frob` with the curve's own trace.

So `galois_tate`, Tate's theorem in the model for the Galois Frobenius's trace, is `tate_ordinary` for the curve.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine RH.CMTorus.HodgeRing

namespace RH.FrobeniusCount

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k]
  [Algebra.IsAlgebraic (ZMod p) k] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

/-- **Frobenius satisfies `π² − a_p π + p = 0` on `W(k)`**, with the point-count trace `a_p = p + 1 − #W(𝔽_p)`. -/
theorem frobenius_charPoly_ap :
    WeilPos.frobeniusPoint k W * WeilPos.frobeniusPoint k W -
        (W.traceOfFrobenius : AddMonoid.End (W⁄k).Point) * WeilPos.frobeniusPoint k W +
      ((p : ℤ) : AddMonoid.End (W⁄k).Point) = 0 := by
  have h := WeilPos.frobenius_charPoly k W
  rw [ZMod.card, frobeniusTrace_eq_traceOfFrobenius] at h
  exact h

/-- **On the Tate module, `σ² − a_p σ + p = 0`.** -/
theorem frobenius_quadratic_tate_ap (ℓ : ℕ) (x : RH.FreyStitch.tateModule (K := k) W ℓ) :
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k • FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k • x -
        W.traceOfFrobenius • FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k • x + (p : ℤ) • x = 0 := by
  have h := frobenius_quadratic_tate (k := k) W ℓ x
  rwa [frobeniusTrace_eq_traceOfFrobenius] at h

/-- **On `E[ℓ]` the Galois Frobenius is the model's Frobenius with the curve's own trace.** At a prime `ℓ ≠ p` where
Frobenius is not a scalar on `E[ℓ]`, a basis with `Frob b₀ = b₁` and `Frob b₁ = −p b₀ + a_p b₁`. -/
theorem galois_companion_ap {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (hns : ∀ c : ZMod ℓ,
      Point.galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) ≠ c • 1) :
    ∃ b : Module.Basis (Fin 2) (ZMod ℓ) (Submodule.torsionBy ℤ (W⁄k).Point ℓ),
      Point.galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) (b 0) = b 1 ∧
      Point.galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) (b 1) =
        (-((p : ℤ) : ZMod ℓ)) • b 0 + ((W.traceOfFrobenius : ℤ) : ZMod ℓ) • b 1 := by
  have h := galois_companion (k := k) W hℓ hns
  rwa [frobeniusTrace_eq_traceOfFrobenius] at h

end RH.FrobeniusCount
