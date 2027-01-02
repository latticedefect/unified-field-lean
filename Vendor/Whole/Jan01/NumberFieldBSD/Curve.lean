import Vendor.Whole.Jan01.NumberFieldBSD.Uses
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDProof

/-!
# An elliptic curve over `ℚ` in OpenAI's number-field BSD

Tom, 2027-01-01: "Commit, then bridge"; "just cite it".

**Cited.** `CurveAbelian`: every elliptic curve `E` over `ℚ` is an abelian variety `A : Points ℚ` with `A(ℚ) ≃+ E(ℚ)` and with the
tree's `curveL E` as a Hasse–Weil `L`-function. This is OpenAI's accepted comparison in their ERH port, stated in the challenge's terms:
`BSD/Common/Cubic/Compat.lean` (`Cubic.grp E` proper, smooth, geometrically integral, `Cubic.isAV`), `Cubic/Basic.lean` (`Cubic.ofPt`,
its field points are Mathlib's) and `BSD/Comparator/Elliptic/{Factors, Fresh, EulerProduct}.lean` (its Euler product is Mathlib's
`L`-series). Not word for word: their statements are about their group schemes `GS`, whose build is deferred on our pin.

**Proved from it and `NumberFieldBSDStatement`.**
* `curve_order`: `ord_{s=1} curveL E = rank E(ℚ)`, the tree's `order_curveL_eq_finrank` (OpenAI's weak BSD) again, now from the number-field
  statement: the two agree.
* `curve_sha_finite`: every Tate–Shafarevich group of the curve's abelian variety is finite.
* `curve_leading`: `curveL^{(r)}(1)/r!` is the BSD quotient `X.B` of every choice of arithmetic data, `r = rank E(ℚ)`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NumberFieldBSD.Curve

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian OAI.AlgebraicGeometry.AbelianVariety

/-- **OpenAI's comparison, cited**: an elliptic curve over `ℚ` is an abelian variety with Mathlib's rational points and the tree's
`curveL` as its Hasse–Weil `L`-function. -/
def CurveAbelian : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ A : Points ℚ, A.IsAV ∧
  Nonempty (E.toAffine.Point ≃+ A.rational) ∧ IsHasseWeilLFunction A (RH.DensityFunctional.curveL E)

variable (H : NumberFieldBSDStatement) (hC : CurveAbelian) (E : WeierstrassCurve ℚ) [E.IsElliptic]
include H hC

theorem rank_eq {A : Points ℚ} (e : E.toAffine.Point ≃+ A.rational) : A.rank = Module.finrank ℤ E.toAffine.Point :=
  (LinearEquiv.finrank_eq e.toIntLinearEquiv).symm

theorem curve_order : analyticOrderAt (RH.DensityFunctional.curveL E) 1 = Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨A, hA, ⟨e⟩, hL⟩ := hC E
  rw [rank_eq_order H A hA hL, rank_eq H hC E e]

theorem curve_sha_finite : ∃ A : Points ℚ, A.IsAV ∧ Nonempty (E.toAffine.Point ≃+ A.rational) ∧ ∀ C, Finite (Sha A C) := by
  obtain ⟨A, hA, he, -⟩ := hC E
  exact ⟨A, hA, he, sha_finite H A hA⟩

theorem curve_leading : ∃ A : Points ℚ, A.IsAV ∧ ∀ X : Arithmetic A,
    iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
      (Module.finrank ℤ E.toAffine.Point).factorial = (X.B : ℂ) := by
  obtain ⟨A, hA, ⟨e⟩, hL⟩ := hC E
  refine ⟨A, hA, fun X => ?_⟩
  rw [← rank_eq H hC E e]
  exact leading_eq H A hA hL X

end RH.NumberFieldBSD.Curve

#print axioms RH.NumberFieldBSD.Curve.curve_order
#print axioms RH.NumberFieldBSD.Curve.curve_sha_finite
#print axioms RH.NumberFieldBSD.Curve.curve_leading
