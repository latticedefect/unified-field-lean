import Vendor.Whole.Dec28.OneFrobenius.SymStalk
import Vendor.Whole.Dec14.FreyStitch.FreyModularity

/-!
# The legs of one Frobenius at every good prime

Tom, 2026-12-28: "go ham claude its candy land here".

The tree's absolute shtuka (`RH.AbsoluteShtuka`, December 14) has legs at the primes of bad reduction: the Frey
modification `Δℤ ⊆ ℤ`, of local degree `v_p(Δ) log p`. This file collects, for a curve over `ℤ`, what the tree now proves
at each good prime `p`, the local data a leg there would carry.

* **The étale leg** (`local_legs`, `frey_local_legs`): for every prime `ℓ ≠ p` Frobenius on the Tate module of the
  reduction has trace `a_p` (the Fermat tree's `apOfModel`) and determinant `p`. For the Frey curve these are the local
  traces that `RH.FreyStitch.FreyHasGaloisRep` asks of a global representation.
* **The crystalline leg** (`leg_degree`): at an ordinary prime the two roots of `X² − a_p X + p` in `ℚ_p` are the unit root
  `u` and `w = p/u` (`RH.FrobeniusCount.uroot`, `wroot`, the Banach fixed point of December 28); the slopes are `0` and `1`,
  and the degree of the modification, `−log ‖det‖_p = −log ‖u w‖_p`, is `log p`.
* **One degree** (`one_degree`): `log p` is at once the crystalline degree, the logarithm of the `ℓ`-adic determinant, and
  the von Mangoldt weight `Λ(p^m)` that the prime side of the explicit formula carries at every power of `p`. Over a
  function field the degree of a closed point `x` is `log N(x)` in the same way.
* **The legs glue** (`LegsGlue`, named, not proved): a continuous representation of `Gal(ℚ̄/ℚ)` whose Frobenius traces
  are the `a_p` at almost every prime. `FreyHasGaloisRep A B` is `LegsGlue (freyAB A B)` (`freyHasGaloisRep_iff`). This
  is the guess of the day stated as a Prop: the local legs proved here are its fibres.

What was there, used by name: `RH.FrobeniusCount.trace_frobenius_tateModule` (trace half: the Fermat tree's
`WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub`; determinant half: `det_frobenius_tateModule_eq_card`);
`WeierstrassCurve.apOfModel`; `RH.FreyStitch.freyAB`, `reductionMod_freyAB`, `FreyHasGaloisRep`;
`RH.GluedGenus.HasGaloisRep`; `RH.FrobeniusCount.uroot`, `wroot`, `uroot_norm`, `wroot_norm`, `uroot_mul_wroot`;
`ArithmeticFunction.vonMangoldt_apply_pow`, `vonMangoldt_apply_prime`.

**Triviality.** `local_legs` is `trace_frobenius_tateModule` at the reduction, `freyHasGaloisRep_iff` is `Iff.rfl`, and
`one_degree` is bookkeeping. They are the join: the local data of one leg, in one statement, at every good prime. The
gluing is not proved.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace RH.OneFrobenius

/-! ## 1. The étale leg -/

/-- **The étale leg at a good prime**: Frobenius on `T_ℓ` of the reduction of `W` has trace `a_p` and determinant `p`. -/
theorem local_legs (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] [(W.reductionMod p).IsElliptic]
    {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod p) k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : ZMod p) ≠ 0) :
    LinearMap.trace ℤ_[ℓ] _ (TateModule.rep ℓ ((W.reductionMod p)⁄k).Point (k ≃ₐ[ZMod p] k)
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) = ((W.apOfModel p : ℤ) : ℤ_[ℓ]) ∧
      LinearMap.det (TateModule.rep ℓ ((W.reductionMod p)⁄k).Point (k ≃ₐ[ZMod p] k)
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) = ((p : ℤ) : ℤ_[ℓ]) :=
  RH.FrobeniusCount.trace_frobenius_tateModule (k := k) (W.reductionMod p) ℓ hℓ

/-- **The Frey curve's étale legs**: at every prime `p` where `E_{A,B}` is elliptic mod `p`, and every `ℓ ≠ p`, the trace of
Frobenius on `T_ℓ` is the Fermat tree's `a_p(E_{A,B})` and the determinant is `p`. -/
theorem frey_local_legs (A B : ℤ) (p : ℕ) [Fact p.Prime]
    [(RH.FreyStitch.freyAB (A : ZMod p) (B : ZMod p)).IsElliptic]
    {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod p) k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : ZMod p) ≠ 0) :
    LinearMap.trace ℤ_[ℓ] _ (TateModule.rep ℓ ((RH.FreyStitch.freyAB (A : ZMod p) (B : ZMod p))⁄k).Point
        (k ≃ₐ[ZMod p] k) (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) =
        (((RH.FreyStitch.freyAB A B).apOfModel p : ℤ) : ℤ_[ℓ]) ∧
      LinearMap.det (TateModule.rep ℓ ((RH.FreyStitch.freyAB (A : ZMod p) (B : ZMod p))⁄k).Point
        (k ≃ₐ[ZMod p] k) (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) = ((p : ℤ) : ℤ_[ℓ]) := by
  have h := RH.FrobeniusCount.trace_frobenius_tateModule (k := k)
    (RH.FreyStitch.freyAB (A : ZMod p) (B : ZMod p)) ℓ hℓ
  rw [WeierstrassCurve.apOfModel, RH.FreyStitch.reductionMod_freyAB]
  exact h

/-! ## 2. The crystalline leg and the one degree -/

/-- **The crystalline leg at an ordinary prime**: slopes `0` and `1`, and the degree `−log ‖det‖_p = log p`. -/
theorem leg_degree {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖RH.FrobeniusCount.uroot ha‖ = 1 ∧ -Real.log ‖RH.FrobeniusCount.wroot ha‖ = Real.log p ∧
      -Real.log ‖RH.FrobeniusCount.uroot ha * RH.FrobeniusCount.wroot ha‖ = Real.log p := by
  refine ⟨RH.FrobeniusCount.uroot_norm ha, ?_, ?_⟩
  · rw [RH.FrobeniusCount.wroot_norm ha, Real.log_inv, neg_neg]
  · rw [norm_mul, RH.FrobeniusCount.uroot_norm ha, one_mul, RH.FrobeniusCount.wroot_norm ha, Real.log_inv, neg_neg]

/-- **One degree, three readings**: for an ordinary curve over `𝔽_p` and `ℓ ≠ p`, the crystalline degree `−log ‖w‖_p`,
the `ℓ`-adic determinant `p`, and the explicit formula's weight `Λ(p^m)` all give `log p`. -/
theorem one_degree {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (hord : ¬ (p : ℤ) ∣ W.traceOfFrobenius)
    {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod p) k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : ZMod p) ≠ 0) :
    -Real.log ‖RH.FrobeniusCount.wroot hord‖ = Real.log p ∧
      LinearMap.det (TateModule.rep ℓ (W⁄k).Point (k ≃ₐ[ZMod p] k)
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) = ((p : ℤ) : ℤ_[ℓ]) ∧
      ∀ m : ℕ, m ≠ 0 → ArithmeticFunction.vonMangoldt (p ^ m) = Real.log p := by
  refine ⟨(leg_degree hord).2.1, (RH.FrobeniusCount.trace_frobenius_tateModule (k := k) W ℓ hℓ).2, fun m hm => ?_⟩
  rw [ArithmeticFunction.vonMangoldt_apply_pow hm, ArithmeticFunction.vonMangoldt_apply_prime Fact.out]

/-! ## 3. The legs glue (named) -/

/-- **The legs glue** (not proved): a continuous `2`-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ)` whose Frobenius
at almost every prime has trace `a_p(W)`. -/
def LegsGlue (W : WeierstrassCurve ℤ) : Prop :=
  RH.GluedGenus.HasGaloisRep 2 (fun p => (W.apOfModel p : ℚ))

/-- **`FreyHasGaloisRep` is the gluing of the Frey curve's legs.** -/
theorem freyHasGaloisRep_iff (A B : ℤ) :
    RH.FreyStitch.FreyHasGaloisRep A B ↔ LegsGlue (RH.FreyStitch.freyAB A B) :=
  Iff.rfl

end RH.OneFrobenius
