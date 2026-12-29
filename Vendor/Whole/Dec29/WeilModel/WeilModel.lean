import Vendor.Whole.Dec29.WeilModel.GeomIrred
import Vendor.Whole.Dec29.WeilModel.Count
import Vendor.Whole.Dec29.WeilHodge.WeilHodge
import Vendor.Whole.Dec18.TurokCmHartnollMp.RankinPower

/-!
# The `H¹` Frobenius of an elliptic curve over `𝔽_q` is `x² − a x + q`, with no hypothesis

Tom, 2026-12-29: "wire it up". `RH.WeilHodge.weil_H1_eq_curveRoots` joined AxiomMath's `weil_conjectures` (Deligne,
through the `ℓ`-adic cohomology of `Ports/AxiomWeil`) to the tree's Frobenius `x² − a x + q` of an elliptic curve `W`
over a finite field `k`, for every smooth proper geometrically irreducible curve `V` with the point counts of `W`
(`IsWeierstrassModel`). Here that input is discharged by the FLT tree's curve glued from `W`'s function field
(`RH.WeilModel.model W`):

* proper and smooth of relative dimension one: `RH.WeilHodge.glued_finite` (`Setup.lean`);
* geometrically irreducible: Stacks 054Q from the port, and `k` algebraically closed in `k(W)` (`GeomIrred.lean`);
* `#Hom_k(Spec 𝔽_{qᵐ}, model W) = #W(𝔽_{qᵐ})`: the affine chart is `Spec k[W]` and the chart at infinity has one point,
  of degree one, from `z (z + a₁ s + a₃ s²) = s (1 + a₂ s + a₄ s² + a₆ s³)` and `Σ e f = 2` (`Count.lean`).

* **`isWeierstrassModel`**: `IsWeierstrassModel p W (model W)`;
* **`weil_H1_curveRoots`**: the port's `H¹` Frobenius multiset of `model W` is `curveRoots W`, the roots of
  `x² − a x + q` with `a` the FLT tree's `traceOfFrobenius`, for every elliptic `W` over every finite field, with no
  hypothesis; **`hasse`**: Hasse's `a² ≤ 4q` read from Deligne's `‖α‖ = √q` through the model;
  **`weil_H1_frobenius`**: over `𝔽_p`, `∏_{α ∈ A 1} (x − α) = x² − a_p x + p`, the polynomial killing `π` on `W(𝔽̄_p)`;
* **`weil_H1_shortW`**: the same for `y² = x³ + A x + B`, `4A³ + 27B² ≠ 0`, in characteristic `≠ 2` (so for `p ≥ 5`,
  `two_ne_zero_of_five_le`), the form the fibrewise family over `{4A³ + 27B² ≠ 0}` calls.

This module imports the AxiomWeil port and is not listed in `Vendor.lean`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

namespace RH.WeilModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

/-- **`model W` is a model of `W`**: it has the points of `W` over every finite extension of `k`. -/
theorem isWeierstrassModel (W : WeierstrassCurve k) [W.IsElliptic] : RH.WeilHodge.IsWeierstrassModel p W (model W) :=
  fun m _ => natCard_points W (FiniteField.Extension k p m)

/-- **The `H¹` Frobenius roots of an elliptic curve over `𝔽_q` are the roots of `x² − a x + q`.** For every elliptic
Weierstrass curve `W` over a finite field `k`, AxiomMath's `weil_conjectures` gives the curve `model W` a system of
Weil multisets, and in every one of them `A 1 = curveRoots W`. No hypothesis. -/
theorem weil_H1_curveRoots (W : WeierstrassCurve k) [W.IsElliptic] :
    (∃ A : ℕ → Multiset ℂ, RH.WeilDischarge.WeilMultisets k (model W) 1 A ∧ A 1 = RH.WeilHodge.curveRoots W) ∧
      ∀ A : ℕ → Multiset ℂ, RH.WeilDischarge.WeilMultisets k (model W) 1 A → A 1 = RH.WeilHodge.curveRoots W := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  exact RH.WeilHodge.weil_H1_eq_curveRoots W (model W) (isWeierstrassModel (p := ringChar k) W)

/-- **Hasse from Deligne, unconditionally**: `a² ≤ 4q` for every elliptic curve over a finite field, read from the
port's `‖α‖ = √q` on `H¹` of `model W`. -/
theorem hasse (W : WeierstrassCurve k) [W.IsElliptic] : W.traceOfFrobenius ^ 2 ≤ 4 * (Nat.card k : ℤ) := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  exact RH.WeilHodge.hasse_of_model W (model W) (isWeierstrassModel (p := ringChar k) W)

/-- **Over `𝔽_p`: `∏_{α ∈ A 1} (x − α) = x² − a_p x + p`**, and this polynomial kills the Frobenius of `W(K)` for every
algebraically closed `K ⊇ 𝔽_p`. No hypothesis on `W` beyond ellipticity. -/
theorem weil_H1_frobenius (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {A : ℕ → Multiset ℂ}
    (hA : RH.WeilDischarge.WeilMultisets (ZMod p) (model W) 1 A)
    (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod p) K] [IsAlgClosed K] [Algebra.IsAlgebraic (ZMod p) K] :
    ((A 1).map (fun z => Polynomial.X - C z)).prod = RH.WeilHodge.frobPoly W.traceOfFrobenius p ∧
      WeilPos.frobeniusPoint K W * WeilPos.frobeniusPoint K W -
          (W.traceOfFrobenius : AddMonoid.End (W.baseChange K).toAffine.Point) * WeilPos.frobeniusPoint K W +
        ((p : ℤ) : AddMonoid.End (W.baseChange K).toAffine.Point) = 0 :=
  RH.WeilHodge.weil_H1_frobenius W (model W) (isWeierstrassModel W) hA K

/-! ## Short Weierstrass curves -/

omit [Fact p.Prime] [Finite k] in
/-- In characteristic `p ≥ 5`, `2 ≠ 0`. -/
theorem two_ne_zero_of_five_le (hp : 5 ≤ p) : (2 : k) ≠ 0 := by
  intro h
  have : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by exact_mod_cast h)
  have := Nat.le_of_dvd two_pos this
  omega

/-- **`y² = x³ + A x + B`, `4A³ + 27B² ≠ 0`, `2 ≠ 0`**: the model of the short Weierstrass curve is a smooth proper
geometrically irreducible curve with its point counts, and its `H¹` Frobenius multiset is `curveRoots`. -/
theorem weil_H1_shortW (h2 : (2 : k) ≠ 0) (A B : k) (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    letI := RH.RankinPower.isElliptic_shortW h2 A B h
    IsProper (model (RH.TowerCancellation.shortW A B)).hom ∧
      SmoothOfRelativeDimension 1 (model (RH.TowerCancellation.shortW A B)).hom ∧
      GeometricallyIrreducible (model (RH.TowerCancellation.shortW A B)).hom ∧
      RH.WeilHodge.IsWeierstrassModel p (RH.TowerCancellation.shortW A B) (model (RH.TowerCancellation.shortW A B)) ∧
      ∀ A' : ℕ → Multiset ℂ, RH.WeilDischarge.WeilMultisets k (model (RH.TowerCancellation.shortW A B)) 1 A' →
        A' 1 = RH.WeilHodge.curveRoots (RH.TowerCancellation.shortW A B) := by
  let _ := RH.RankinPower.isElliptic_shortW h2 A B h
  exact ⟨inferInstance, inferInstance, inferInstance, isWeierstrassModel _, (weil_H1_curveRoots _).2⟩

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- **A test case, so that the hypotheses are seen to be met**: `y² = x³ + x + 1` over `𝔽₅` (`4 + 27 = 31 ≠ 0` in
`𝔽₅`): every system of Weil multisets of its model has `A 1 = curveRoots`. -/
theorem weil_H1_shortW_five :
    letI := RH.RankinPower.isElliptic_shortW (F := ZMod 5) (by decide) 1 1 (by decide)
    ∀ A : ℕ → Multiset ℂ,
      RH.WeilDischarge.WeilMultisets (ZMod 5) (model (RH.TowerCancellation.shortW (1 : ZMod 5) 1)) 1 A →
        A 1 = RH.WeilHodge.curveRoots (RH.TowerCancellation.shortW (1 : ZMod 5) 1) := by
  let _ := RH.RankinPower.isElliptic_shortW (F := ZMod 5) (by decide) 1 1 (by decide)
  exact (weil_H1_curveRoots _).2

end RH.WeilModel
