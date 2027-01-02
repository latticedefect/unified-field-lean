import Vendor.Whole.Dec29.DeuringQ.Lift
import Vendor.Whole.Jan01.Frobenius163.Frob167

/-!
# `π = −2 + √−163` is the Frobenius at 167, by Deuring

Tom, 2027-01-01: "prove π is the Frobenius at 167 by Deuring".

`Frob167.lean` proved `a₁₆₇ = −4` by counting points and that `π = −2 + √−163` is a root of `T² + 4T + 167` in `ℤ[√−163]`.
Here the Frobenius endomorphism itself.

**The curve at 167.** Over `𝔽₁₆₇` the curve with complex multiplication by `ℚ(√−163)` is `y² = x³ + 87x + 54`
(`Frob167.short_iff`, completing the square on `y² + y = x³ + 87x + 12`): the model `model167`, with `171` affine points
(`card_model_affine`), so its trace of Frobenius in the FLT tree's sense is `−4` (**`trace_model`**), agreeing with
`Frob167.trace_eq`.

**The Frobenius is `π`.** On the points of the curve over `𝔽̄₁₆₇`, the Frobenius `φ : (x, y) ↦ (x¹⁶⁷, y¹⁶⁷)` satisfies
`φ² + 4φ + 167 = 0` (**`frobenius_equation`**, from FLT's `frobCharEqOnPoints` through `RH.DeuringQ.frobShiftF_charPoly`).
So `ρ = φ + 2` is an endomorphism with `ρ² = −163` (**`sqrt_neg_163`**): the reduced curve has the multiplication by `√−163`,
and its Frobenius is `φ = −2 + ρ`, the element `π = −2 + √−163` of `ℤ[√−163]` (**`frobenius_is_pi`**).

**Deuring.** Deuring's lifting theorem (FLT's `DeuringLocal.main_at`, in the tree as `RH.DeuringQ.exists_liftAtF`) lifts the
reduced curve with its Frobenius to characteristic zero: there is a curve `E'` over the valuation ring of the place over 167,
with good reduction and reduction isomorphic to the curve over `𝔽̄₁₆₇`, and an endomorphism `β'` of `E'` in characteristic 0
whose reduction is `φ + n` for the tree's choice of `n` (**`frobenius_lifts`**). So `β' − n` is an endomorphism in
characteristic 0 reducing to `π`.

**What it is not.** That the lift `E'` is the curve `26569.a1` of `Frob167.E`: the lift is a curve with complex
multiplication by an order containing `ℤ[β']`, and the tree does not identify it with the given model. The `D = −7` case
of the other direction (the complex multiplication of the given curve, reduced, is the Frobenius) is
`RH.PlaneSeven.reduction_is_frobenius`, by Vélu's formula of degree 2; at `−163` that formula has degree 167 and is not
written.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Frobenius163

open WeierstrassCurve RH.DeuringQ RH.DeuringCount

instance fact167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

section kernel

attribute [-instance] Classical.decEq Classical.propDecidable

theorem model_nonsingular : (4 : ZMod 167) * 87 ^ 3 + 27 * 54 ^ 2 ≠ 0 := by decide

/-- `171` affine points. -/
theorem card_model_affine :
    (Finset.univ.filter fun P : ZMod 167 × ZMod 167 => P.2 ^ 2 = P.1 ^ 3 + 87 * P.1 + 54).card = 171 := by
  decide +kernel

end kernel

/-- The curve at 167 as a short model: `y² = x³ + 87x + 54` over `𝔽₁₆₇`. -/
def model167 : ModelF (ZMod 167) := ⟨(87, 54), model_nonsingular⟩

theorem model_equation_iff (x y : ZMod 167) :
    (curveF (ZMod 167) model167).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 87 * x + 54 := by
  rw [Affine.equation_iff]
  simp [curveF, model167, RH.TowerCancellation.shortW]

/-- **The trace of Frobenius of the curve at 167 is `−4`.** -/
theorem trace_model : traceF (ZMod 167) model167 = -4 := by
  have := isElliptic_curveF 167 (ZMod 167) (by norm_num) model167
  have hc : Nat.card (curveF (ZMod 167) model167).toAffine.Point = 172 := by
    rw [Nat.card_congr (Affine.pointEquiv (curveF (ZMod 167) model167).toAffine)]
    rw [show Nat.card (WithZero {xy : ZMod 167 × ZMod 167 // (curveF (ZMod 167) model167).toAffine.Equation xy.1 xy.2}) =
      Nat.card (Option {xy : ZMod 167 × ZMod 167 // (curveF (ZMod 167) model167).toAffine.Equation xy.1 xy.2}) from rfl,
      Finite.card_option,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 167 × ZMod 167 => model_equation_iff xy.1 xy.2),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert congrArg (fun n => n + 1) card_model_affine
  show (curveF (ZMod 167) model167).traceOfFrobenius = -4
  rw [traceOfFrobenius, card, hc, Nat.card_zmod]
  norm_num

/-- The Frobenius `φ : (x, y) ↦ (x¹⁶⁷, y¹⁶⁷)` on the points over `𝔽̄₁₆₇`, shifted by `n`: `φ + n`. -/
abbrev frobAt (n : ℤ) := frobShiftF 167 (ZMod 167) model167 n

/-- **The Frobenius satisfies `φ² + 167 = −4φ`**, that is `φ² + 4φ + 167 = 0`, on every point over `𝔽̄₁₆₇`. -/
theorem frobenius_equation (P : ((curveF (ZMod 167) model167).baseChange (kbar 167)).toAffine.Point) :
    frobAt 0 (frobAt 0 P) + 167 • P = -(4 • frobAt 0 P) := by
  have := isElliptic_curveF 167 (ZMod 167) (by norm_num) model167
  have h := congrArg (fun f => f P) (frobShiftF_charPoly 167 (ZMod 167) model167 0)
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h
  rw [trace_model, ZMod.card] at h
  simp only [mOfQ] at h
  norm_num at h
  exact h

/-- **`ρ = φ + 2` is a square root of `−163`**: `ρ ∘ ρ = −163` on the points over `𝔽̄₁₆₇`. -/
theorem sqrt_neg_163 (P : ((curveF (ZMod 167) model167).baseChange (kbar 167)).toAffine.Point) :
    frobAt 2 (frobAt 2 P) = (-163 : ℤ) • P := by
  have := isElliptic_curveF 167 (ZMod 167) (by norm_num) model167
  have h := congrArg (fun f => f P) (frobShiftF_charPoly 167 (ZMod 167) model167 2)
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h
  rw [trace_model, ZMod.card] at h
  simp only [mOfQ] at h
  norm_num at h
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_zsmul, neg_neg]
  exact h

/-- **The Frobenius is `π = −2 + √−163`**: `φ = ρ − 2` with `ρ² = −163`, the image of `Frob167.frob = ⟨−2, 1⟩`. -/
theorem frobenius_is_pi (P : ((curveF (ZMod 167) model167).baseChange (kbar 167)).toAffine.Point) :
    frobAt 0 P = (frobAt 0 P + (2 : ℤ) • P) + (-2 : ℤ) • P ∧ frobAt 2 P = frobAt 0 P + (2 : ℤ) • P ∧
      frobAt 2 (frobAt 2 P) = (-163 : ℤ) • P ∧ frob.re = -2 ∧ frob.im = 1 := by
  refine ⟨by rw [add_assoc, ← add_zsmul]; simp, ?_, sqrt_neg_163 P, rfl, rfl⟩
  simp [frobShiftF]

/-- **Deuring: the Frobenius at 167 lifts to characteristic zero.** The reduced curve with `φ + n` (the tree's `n`) lifts to a
curve `E'` with good reduction over the valuation ring of the place over 167 and an endomorphism `β'` of `E'` reducing to
`φ + n` (`RH.DeuringCount.LiftAt`). -/
theorem frobenius_lifts :
    Nonempty (LiftAt 167 ((curveF (ZMod 167) model167).baseChange (kbar 167))
      (frobAt (nOfQ 167 (Fintype.card (ZMod 167)) (-4)))) :=
  exists_liftAtF 167 (ZMod 167) (by norm_num) (t := -4) (by rw [ZMod.card]; norm_num) (by norm_num) model167 trace_model

end RH.Frobenius163

#print axioms RH.Frobenius163.trace_model
#print axioms RH.Frobenius163.frobenius_equation
#print axioms RH.Frobenius163.sqrt_neg_163
#print axioms RH.Frobenius163.frobenius_is_pi
#print axioms RH.Frobenius163.frobenius_lifts
