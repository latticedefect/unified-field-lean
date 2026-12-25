import Vendor.Whole.Dec25.InputJoins.MordellWeilInput
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDProof
import Vendor.Whole.Dec24.FourRows.FourRows

/-!
# Points of bounded height against the order of vanishing of `L(E, s)` at `1` (E3 of the map)

`dag/plans/2026-12-25_big_picture.md` §5, part E, item E3: Alpöge's `CanonicalHeights.PolynomialBounds.HeightGap`
(`Vendor/Whole/Dec13/AlpogeStatements/LangSilvermanConjecture.lean`) with the tree's `order_curveL_eq_finrank` bounds the
points of canonical height at most `T` on `E/ℚ` by `B (√(BT) + 1)^(ord_{s=1} L(E,s))`.

What is used, by name:
* `RH.InputJoins.MordellWeilInput.rank_le_finrank_of_addEquiv`, `IsWeierstrassModel` (`MordellWeilInput.lean`, this folder),
  with Stoll's `WeierstrassCurve.Affine.fg_point_of_numberField` (`Vendor/Whole/Dec19/MordellWeil/Stoll/MordellWeil.lean:123`).
* `RH.DensityFunctional.order_curveL_eq_finrank : analyticOrderNatAt (curveL E) 1 = Module.finrank ℤ E.toAffine.Point` and
  `RH.DensityFunctional.weakBSD_rat` (`Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean`), OpenAI's `weakBSD` by name.
* `RH.FourRows.integralPoints_le_order` (`Vendor/Whole/Dec24/FourRows/FourRows.lean`), which takes `WeakBSD` as a
  hypothesis (its `LogMaxCondition_2` is now supplied by project 05); `RH.MordellWeil.isElliptic_shortWeierstrass` (`Vendor/Whole/Dec19/MordellWeil/HeightDoor.lean:157`).
* `HeightGap` is Alpöge's open claim (upstream leaves its proof out): a named hypothesis.

The two sides do not meet in one type: `HeightGap` is about Alpöge's `AbelianVariety` over a `K : IntermediateField ℚ ℚ̄`,
here `K = ⊥` (that is `ℚ`), and `order_curveL_eq_finrank` about Mathlib's `WeierstrassCurve ℚ`. The join takes a model
(`IsQModel A E`: `A.dim = 1` and `RationalPoint A ≃+ E.toAffine.Point`), the missing map of `MordellWeilInput.lean`.
The height counted is Alpöge's `c.canon` for an embedding `c` of `A`, not the tree's `RH.MordellWeil.canon` on
`y² = x³ + Ax + B`: identifying the two needs the embedding to be the Weierstrass coordinates, which is part of the same
missing construction.

What is new here:
* `finrank_bot`: `[⊥ : ℚ] = 1` for `⊥ : IntermediateField ℚ ℚ̄`, and the `NumberField` instance on it.
* **`heightGap_order`**: under `HeightGap`, for a model `A` of an elliptic `E/ℚ` and any embedding `c`, the points of
  `c.canon P ≤ T` number at most `B (⌊√(BT)⌋ + 1)^(ord_{s=1} L(E,s))`, `B = 2^(ack 32 1)`, `L(E, s) = curveL E` the entire
  `L`-function. The rank is replaced by the order of vanishing, with no BSD hypothesis.
* `heightGap_order_of_weierstrassAbelian`: the same for every elliptic `E/ℚ` from the named construction.
* **`integralPoints_le_order_bsd`**: `integralPoints_le_order` with `WeakBSD` supplied by OpenAI's proof: one `C` with at most
  `C^(1 + r)` integral points on every scaling-minimal `y² = x³ + Ax + B`, `r` the order at `1` of any meromorphic
  continuation of its `L`-series, **with no hypothesis**: `LogMaxCondition_2` is proved in
  `Vendor/Whole/Dec25/AlpogeP05Bridge/LogMax.lean` (`RH.AlpogeP05Bridge.logMaxCondition_2`) from project 05 (all 2,254
  modules of `Ports/AlpogeP05` compile), and `RH.FourRows.integralPoints_le_order` uses it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InputJoins.MordellWeilInput

open Alpoge.LangSilvermanConjecture
open Alpoge.LangSilvermanConjecture.Arithmetic.AbelianHeights
open Alpoge.LangSilvermanConjecture.CanonicalHeights
open Alpoge.LangSilvermanConjecture.CanonicalHeights.PolynomialBounds

/-- `ℚ` inside `ℚ̄`, as Alpöge's ground field. -/
abbrev groundQ : Ground := ⊥

instance numberField_groundQ : NumberField groundQ where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ groundQ).injective
  to_finiteDimensional := inferInstanceAs (FiniteDimensional ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)))

/-- `[ℚ : ℚ] = 1` for the bottom intermediate field. -/
theorem finrank_bot : Module.finrank ℚ groundQ = 1 := IntermediateField.finrank_bot

/-- **The missing map over `ℚ`, at one curve**: `A` is one of Alpöge's abelian varieties over `ℚ ⊆ ℚ̄`, of dimension one, whose
rational points are those of the elliptic curve `E/ℚ` as a group. -/
def IsQModel (A : AbelianVariety groundQ) (E : WeierstrassCurve ℚ) : Prop :=
  A.dim = 1 ∧ Nonempty (RationalPoint A ≃+ E.toAffine.Point)

/-- **The missing map over `ℚ`**: every elliptic curve over `ℚ` has such a model. A named construction. -/
def WeierstrassAbelianQ : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ A : AbelianVariety groundQ, IsQModel A E

/-- Every subgroup of `A(ℚ)` has rank at most the order of vanishing of `L(E, s)` at `1`. -/
theorem rank_le_order {A : AbelianVariety groundQ} (E : WeierstrassCurve ℚ) [E.IsElliptic] (h : IsQModel A E)
    (Γ : AddSubgroup (RationalPoint A)) :
    Module.rank ℤ Γ ≤ (analyticOrderNatAt (RH.DensityFunctional.curveL E) 1 : Cardinal) := by
  obtain ⟨-, ⟨e⟩⟩ := h
  have : AddGroup.FG E.toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  rw [RH.DensityFunctional.order_curveL_eq_finrank E]
  exact rank_le_finrank_of_addEquiv e Γ

/-- **Alpöge's height gap with the rank replaced by the order of vanishing**: under `HeightGap`, for a model `A` of an
elliptic curve `E/ℚ` and every embedding `c` of `A`, the rational points with `c.canon P ≤ T` number at most
`B (⌊√(BT)⌋ + 1)^(ord_{s=1} L(E,s))`, `B = 2^(ack 32 1)`, with `L(E, s)` the entire `curveL E`. -/
theorem heightGap_order (hG : HeightGap) (E : WeierstrassCurve ℚ) [E.IsElliptic] {A : AbelianVariety groundQ}
    (h : IsQModel A E) {m : ℕ} (c : Embedding A m) (T : ℕ) :
    {P : RationalPoint A | c.canon P ≤ (T : ℝ)}.encard ≤
      ((2 ^ ack 32 1) * ((2 ^ ack 32 1 * T).sqrt + 1) ^ analyticOrderNatAt (RH.DensityFunctional.curveL E) 1 : ℕ) := by
  have hdim : A.dim = 1 := h.1
  obtain ⟨-, h2⟩ := hG groundQ A m c
  have hB := h2 (analyticOrderNatAt (RH.DensityFunctional.curveL E) 1) T ⊤ (rank_le_order E h ⊤)
  have hset : {P ∈ (⊤ : AddSubgroup (RationalPoint A)) | c.canon P ≤ (T : ℝ)} =
      {P : RationalPoint A | c.canon P ≤ (T : ℝ)} := by
    ext P; simp
  rw [hset, hdim, finrank_bot, mul_one] at hB
  exact hB

/-- **The same for every elliptic curve over `ℚ`**, from `HeightGap` and the named construction `WeierstrassAbelianQ`. -/
theorem heightGap_order_of_weierstrassAbelian (hG : HeightGap) (hW : WeierstrassAbelianQ) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] :
    ∃ A : AbelianVariety groundQ, IsQModel A E ∧
      ∀ (m : ℕ) (c : Embedding A m) (T : ℕ), {P : RationalPoint A | c.canon P ≤ (T : ℝ)}.encard ≤
        ((2 ^ ack 32 1) * ((2 ^ ack 32 1 * T).sqrt + 1) ^ analyticOrderNatAt (RH.DensityFunctional.curveL E) 1 : ℕ) := by
  obtain ⟨A, hA⟩ := hW E inferInstance
  exact ⟨A, hA, fun m c T => heightGap_order hG E hA c T⟩

section IntegralPoints

open Alpoge.Corollaries Alpoge.AbcStatement RH.MordellWeil RH.BsdRank WeierstrassCurve

/-- **Integral points against the order of vanishing, with `WeakBSD` supplied**: `RH.FourRows.integralPoints_le_order`
with OpenAI's `weakBSD` (`RH.DensityFunctional.weakBSD_rat`) in place of its `WeakBSD` hypothesis, and Alpöge's Hall–Lang
bound `LogMaxCondition_2` proved by his project 05 (`RH.AlpogeP05Bridge.logMaxCondition_2`): with no hypothesis, one `C` bounds the integral points of every scaling-minimal `y² = x³ + Ax + B` by `C^(1 + r)`, `r`
the order at `1` of any meromorphic continuation of its `L`-series. -/
theorem integralPoints_le_order_bsd :
    ∃ C : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
      ∀ {L : ℂ → ℂ}, HasMeromorphicContinuation (shortWeierstrass A B) L →
      ∀ s : Finset (ShortWeierstrassPoint A B), (∀ P ∈ s, IsIntegralPoint P) →
        ∃ r : ℕ, meromorphicOrderAt L 1 = (r : ℤ) ∧ s.card ≤ C ^ (1 + r) := by
  obtain ⟨C, hC⟩ := RH.FourRows.integralPoints_le_order
  refine ⟨C, fun A B hd hm L hL s hs => ?_⟩
  have := isElliptic_shortWeierstrass hd
  exact hC A B hd hm (RH.DensityFunctional.weakBSD_rat _) hL s hs

end IntegralPoints

end RH.InputJoins.MordellWeilInput

#print axioms RH.InputJoins.MordellWeilInput.finrank_bot
#print axioms RH.InputJoins.MordellWeilInput.rank_le_order
#print axioms RH.InputJoins.MordellWeilInput.heightGap_order
#print axioms RH.InputJoins.MordellWeilInput.heightGap_order_of_weierstrassAbelian
#print axioms RH.InputJoins.MordellWeilInput.integralPoints_le_order_bsd
#print axioms RH.DensityFunctional.order_curveL_eq_finrank
#print axioms RH.DensityFunctional.weakBSD_rat
#print axioms RH.FourRows.integralPoints_le_order
