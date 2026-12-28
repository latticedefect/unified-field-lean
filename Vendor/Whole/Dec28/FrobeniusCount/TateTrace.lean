import Vendor.Whole.Dec28.FrobeniusCount.Joins
import Vendor.FLT.P2M.Sol.S_WeierstrassCurve_det_frobenius_tateModule_eq_card

/-!
# The `ℓ`-adic characteristic polynomial of Frobenius is `X² − a_p X + p`

Let `W` be an elliptic curve over `𝔽_p`, `ℓ ≠ p` a prime, and `T_ℓ` the FLT tree's `ℓ`-adic Tate module of `W` over an
algebraic closure (`TateModule ℓ`, free of rank two over `ℤ_ℓ`, `TateModule.basisOfCard`), with the Galois Frobenius
`σ` acting through `TateModule.rep`.

* `tate_frobenius_quadratic`: `σ² − a_p σ + p = 0` on `T_ℓ`. The relation holds on every point
  (`frobenius_charPoly_ap`, from `t = a_p`), hence on every compatible sequence.
* The FLT tree proves `det(σ | T_ℓ) = p` (`P2M`'s `det_frobenius_tateModule_eq_card`, from the Weil pairing).
* `trace_frobenius_tateModule`: `tr(σ | T_ℓ) = a_p`. Cayley–Hamilton (`RH.FreyStitch.sq_sub_trace_add_det`) and the
  relation give `(tr σ − a_p) σ = 0`. Taking determinants gives `(tr σ − a_p)² p = 0` in `ℤ_ℓ`, so `tr σ = a_p`. No
  cyclic vector is needed.

So for every prime `ℓ ≠ p` the characteristic polynomial of Frobenius on `T_ℓ` is `X² − a_p X + p`. It has integer
coefficients, does not depend on `ℓ`, and is the characteristic polynomial of the model's `frob` (`frob_quadratic`).

**What was there** (found after this file was written; joins §174). The trace half is already in the Fermat tree:
`WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub` gives `tr(σ | T_ℓ) = #F + 1 − #W(F)` over every finite
field `F`, and `RH.CurveZeta.trace_rep_pow` (December 25) carries it to every power `σⁿ` and every `𝔽_{pⁿ}`. The proof
here is a second route, from the relation on points and the determinant.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace RH.FrobeniusCount

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k]
  [Algebra.IsAlgebraic (ZMod p) k] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

set_option quotPrecheck false in
local notation "Fℓ" =>
  TateModule.rep ℓ (W⁄k).Point (k ≃ₐ[ZMod p] k) (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)

/-- **Frobenius on the Tate module satisfies `X² − a_p X + p`.** -/
theorem tate_frobenius_quadratic :
    Fℓ * Fℓ - ((W.traceOfFrobenius : ℤ) : ℤ_[ℓ]) • Fℓ +
      ((p : ℤ) : ℤ_[ℓ]) • (1 : Module.End ℤ_[ℓ] (TateModule ℓ (W⁄k).Point)) = 0 := by
  have hπ := frobenius_charPoly_ap (k := k) W
  ext x : 1
  apply Subtype.ext
  funext n
  have hx := congrArg (fun φ : AddMonoid.End (W⁄k).Point => φ ((x : ℕ → (W⁄k).Point) n)) hπ
  have hx' : WeilPos.frobeniusPoint k W (WeilPos.frobeniusPoint k W ((x : ℕ → (W⁄k).Point) n)) -
      W.traceOfFrobenius • WeilPos.frobeniusPoint k W ((x : ℕ → (W⁄k).Point) n) +
        (p : ℤ) • (x : ℕ → (W⁄k).Point) n = 0 := by
    rw [← AddMonoid.End.intCast_apply, ← AddMonoid.End.intCast_apply]
    exact hx
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply, LinearMap.zero_apply, Int.cast_smul_eq_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_sub,
    AddSubgroup.coe_zsmul, AddSubgroup.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    TateModule.rep_apply]
  rw [RH.FreyStitch.frobenius_smul_eq (k := k) W, RH.FreyStitch.frobenius_smul_eq (k := k) W]
  exact hx'

/-- **The `ℓ`-adic trace of Frobenius is `a_p`**, for every prime `ℓ ≠ p`. With `det = p` (FLT) the characteristic
polynomial of Frobenius on `T_ℓ` is `X² − a_p X + p`. -/
theorem trace_frobenius_tateModule (hℓ : (ℓ : ZMod p) ≠ 0) :
    LinearMap.trace ℤ_[ℓ] (TateModule ℓ (W⁄k).Point) Fℓ = ((W.traceOfFrobenius : ℤ) : ℤ_[ℓ]) ∧
      LinearMap.det Fℓ = ((p : ℤ) : ℤ_[ℓ]) := by
  have hℓk : ∀ n : ℕ, ((ℓ ^ n : ℕ) : k) ≠ 0 := fun n => by
    rw [Nat.cast_pow]
    refine pow_ne_zero _ fun h => hℓ ?_
    rw [← map_natCast (algebraMap (ZMod p) k), map_eq_zero] at h
    exact h
  have hcard : ∀ n : ℕ,
      Nat.card (Submodule.torsionBy ℤ (W⁄k).Point ((ℓ ^ n : ℕ) : ℤ)) = (ℓ ^ n) ^ 2 :=
    fun n => W.card_torsion_of_isAlgClosed (K := k) (hℓk n)
  let b := TateModule.basisOfCard hcard
  have hdet : LinearMap.det Fℓ = ((p : ℤ) : ℤ_[ℓ]) := by
    have h := P2MW.S_WeierstrassCurve_det_frobenius_tateModule_eq_card.solution W
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)
      (fun x => by rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply]) ℓ hℓ
    rw [ZMod.card] at h
    rw [h, Int.cast_natCast]
  refine ⟨?_, hdet⟩
  have hCH := RH.FreyStitch.sq_sub_trace_add_det b Fℓ
  have hrel := tate_frobenius_quadratic (k := k) W ℓ
  rw [hdet] at hCH
  have h0 : (LinearMap.trace ℤ_[ℓ] (TateModule ℓ (W⁄k).Point) Fℓ - ((W.traceOfFrobenius : ℤ) : ℤ_[ℓ])) • Fℓ = 0 := by
    linear_combination (norm := module) hrel - hCH
  by_contra hne
  have hc := sub_ne_zero.mpr hne
  have : Module.Free ℤ_[ℓ] (TateModule ℓ (W⁄k).Point) := Module.Free.of_basis b
  have hd := congrArg LinearMap.det h0
  rw [LinearMap.det_smul, hdet, LinearMap.det_zero' b, Module.finrank_eq_card_basis b, Fintype.card_fin] at hd
  have hp0 : ((p : ℤ) : ℤ_[ℓ]) ≠ 0 := by
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact hc ((pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hd).resolve_right hp0))

end RH.FrobeniusCount
