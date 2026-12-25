import Vendor.Whole.Dec13.AlpogeStatements.LangSilvermanConjecture
import Vendor.Whole.Dec19.MordellWeil.Stoll.MordellWeil

/-!
# Mordell–Weil supplies the finitely generated group of Alpöge's height statements (E6 of the map)

`dag/plans/2026-12-25_big_picture.md` §5, part E, item E6: Alpöge's statements on abelian varieties over number fields
(`Alpoge.LangSilvermanConjecture`, `Vendor/Whole/Dec13/AlpogeStatements/LangSilvermanConjecture.lean`) bound the points of a
subgroup `Γ` of `A(K)` of rank at most `r`. Applied to the whole group they need `A(K)` to have finite rank: that is
Mordell–Weil. For an elliptic curve the tree has it, Stoll's theorem.

What is used, by name:
* `WeierstrassCurve.Affine.fg_point_of_numberField : AddGroup.FG W.Point` (Stoll,
  `Vendor/Whole/Dec19/MordellWeil/Stoll/MordellWeil.lean:123`), for `W` elliptic over a number field.
* Alpöge's `Arithmetic.AbelianHeights.AbelianVariety` (an `Over (Spec K)` with a `GrpObj`, proper, geometrically integral),
  `CanonicalHeights.RationalPoint A := A.points (RingHom.id K)` (`Additive (Spec K ⟶ A)` in `Over (Spec K)`),
  `CanonicalHeights.Embedding`, `Embedding.canon`, and `CanonicalHeights.PolynomialBounds.HeightGap`
  (all in `LangSilvermanConjecture.lean`). `HeightGap` is his open claim: upstream leaves its proof out, so it stays a named
  hypothesis here.

The missing map, named (`IsWeierstrassModel`). His statements are about his `AbelianVariety`s; Stoll's theorem is about
Mathlib's `WeierstrassCurve.Affine.Point`. Nothing in the tree turns a Weierstrass curve into one of his abelian
varieties. What OpenAI's port has toward it (`Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Modularity/EC/`, all built):
the projective scheme `EC.scheme : SchFT R` of a Weierstrass curve (`Scheme.lean:91`), proper (`Rigidity.lean:163`), smooth
(`Scheme.lean:454`), integral over a domain (`Charts.lean:437`), base change as a pullback (`Scheme.lean:258, 280`), its
ring-valued points as `(E.map i).Pt` (`Scheme.lean:162`), the functorial group law on `Pt` (`Law.lean:431, 455`), and
`Pt ≃+ E.toAffine.Point` over a field (`Law.lean:466`), with `exists_hom_of_bmap` (`Scheme.lean:35`) making morphisms out of
natural maps on points. Not written anywhere: the `GrpObj` structure on `Over (Spec K)` (the group law as morphisms of the
fibre product over `Spec K`, with its axioms), `GeometricallyIntegral` for the structure map (every field base change),
the identification of `Sp R` with `Spec (.of K)` and of his `points` (`Over`-maps from `Spec K`) with OpenAI's `pt`, and
the group law of `Additive (Spec K ⟶ A)` from that `GrpObj` with OpenAI's. `IsWeierstrassModel A W` records what the joins
need of that construction: `A.dim = 1` and `RationalPoint A ≃+ W.toAffine.Point`.

What is new here:
* `fg_of_addEquiv`, `rank_le_finrank_of_addEquiv`: a group isomorphic to a finitely generated one is finitely generated, and
  every subgroup has rank at most the finite rank of the other.
* **`fg_rationalPoint`**: if `A` is a Weierstrass model of an elliptic `W` over a number field `K`, `A(K)` is finitely
  generated (Stoll).
* **`rank_le_finrank_of_model`**, `rank_rationalPoint`: every subgroup of `A(K)` has rank at most `rank W(K)`, and
  `rank A(K) = rank W(K)`.
* **`heightGap_rationalPoint`**: `HeightGap` applied to the whole group `A(K)`: the points of `c.canon P ≤ T` number at most
  `B (√(BT) + 1)^(rank W(K))`, `B = (2 [K : ℚ])^(ack 32 1)`. Conditional on `HeightGap` and on the model.
* `heightGap_of_weierstrassAbelian`: the same for every elliptic `W` over `K` from the named construction
  `WeierstrassAbelian K`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InputJoins.MordellWeilInput

open Alpoge.LangSilvermanConjecture
open Alpoge.LangSilvermanConjecture.Arithmetic.AbelianHeights
open Alpoge.LangSilvermanConjecture.CanonicalHeights
open Alpoge.LangSilvermanConjecture.CanonicalHeights.PolynomialBounds

open scoped Classical

section Groups

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- A group isomorphic to a finitely generated group is finitely generated. -/
theorem fg_of_addEquiv (e : G ≃+ H) [AddGroup.FG H] : AddGroup.FG G :=
  AddGroup.fg_of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective

/-- Every subgroup of a group isomorphic to a finitely generated group `H` has rank at most the (finite) rank of `H`. -/
theorem rank_le_finrank_of_addEquiv (e : G ≃+ H) [hH : AddGroup.FG H] (Γ : AddSubgroup G) :
    Module.rank ℤ Γ ≤ (Module.finrank ℤ H : Cardinal) := by
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.mpr hH
  have h1 : Module.rank ℤ Γ ≤ Module.rank ℤ G :=
    LinearMap.rank_le_of_injective Γ.subtype.toIntLinearMap Subtype.val_injective
  have h2 : Module.rank ℤ G = Module.rank ℤ H := e.toIntLinearEquiv.rank_eq
  have h3 : Module.rank ℤ H < Cardinal.aleph0 := Module.rank_lt_aleph0 ℤ H
  calc Module.rank ℤ Γ ≤ Module.rank ℤ G := h1
    _ = Module.rank ℤ H := h2
    _ = (Module.finrank ℤ H : Cardinal) := (Cardinal.cast_toNat_of_lt_aleph0 h3).symm

end Groups

/-- **The missing map, at one curve**: `A` is one of Alpöge's abelian varieties of dimension one whose rational points are
the points of the Weierstrass curve `W`, as a group. The tree has no construction of such an `A` from `W` (see the module
docstring for what OpenAI's port supplies toward it and what is not written). -/
def IsWeierstrassModel {K : Ground} (A : AbelianVariety K) (W : WeierstrassCurve K) : Prop :=
  A.dim = 1 ∧ Nonempty (RationalPoint A ≃+ W.toAffine.Point)

/-- **The missing map, over a field `K`**: every elliptic curve over `K` has a Weierstrass model among Alpöge's abelian
varieties. A named construction, not proved here. -/
def WeierstrassAbelian (K : Ground) : Prop :=
  ∀ W : WeierstrassCurve K, W.IsElliptic → ∃ A : AbelianVariety K, IsWeierstrassModel A W

variable {K : Ground} [NumberField K]

/-- **Mordell–Weil for a Weierstrass model**: the rational points of a model of an elliptic curve over a number field
form a finitely generated group (Stoll's `fg_point_of_numberField` through the isomorphism). -/
theorem fg_rationalPoint {A : AbelianVariety K} {W : WeierstrassCurve K} [W.IsElliptic]
    (h : IsWeierstrassModel A W) : AddGroup.FG (RationalPoint A) := by
  obtain ⟨-, ⟨e⟩⟩ := h
  have : AddGroup.FG W.toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  exact fg_of_addEquiv e

/-- **Every subgroup of `A(K)` has rank at most `rank W(K)`**, for a model `A` of an elliptic `W` over a number field. -/
theorem rank_le_finrank_of_model {A : AbelianVariety K} {W : WeierstrassCurve K} [W.IsElliptic]
    (h : IsWeierstrassModel A W) (Γ : AddSubgroup (RationalPoint A)) :
    Module.rank ℤ Γ ≤ (Module.finrank ℤ W.toAffine.Point : Cardinal) := by
  obtain ⟨-, ⟨e⟩⟩ := h
  have : AddGroup.FG W.toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  exact rank_le_finrank_of_addEquiv e Γ

/-- **`rank A(K) = rank W(K)`**, finite, for a model `A` of an elliptic `W` over a number field. -/
theorem rank_rationalPoint {A : AbelianVariety K} {W : WeierstrassCurve K} [W.IsElliptic]
    (h : IsWeierstrassModel A W) :
    Module.rank ℤ (RationalPoint A) = (Module.finrank ℤ W.toAffine.Point : Cardinal) := by
  obtain ⟨-, ⟨e⟩⟩ := h
  have hfg : AddGroup.FG W.toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  have : Module.Finite ℤ W.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  rw [e.toIntLinearEquiv.rank_eq]
  exact (Cardinal.cast_toNat_of_lt_aleph0 (Module.rank_lt_aleph0 ℤ W.toAffine.Point)).symm

/-- **Alpöge's height gap on the whole group `A(K)`, with Mordell–Weil supplying the rank**: under `HeightGap`, for a
model `A` of an elliptic `W` over a number field `K` and any embedding `c` of `A`, the rational points of canonical height
`c.canon P ≤ T` number at most `B (⌊√(BT)⌋ + 1)^(rank W(K))`, with Alpöge's `B = (2 [K : ℚ])^(ack 32 1)`. -/
theorem heightGap_rationalPoint (hG : HeightGap) {A : AbelianVariety K} {W : WeierstrassCurve K} [W.IsElliptic]
    (h : IsWeierstrassModel A W) {m : ℕ} (c : Embedding A m) (T : ℕ) :
    {P : RationalPoint A | c.canon P ≤ (T : ℝ)}.encard ≤
      (((2 * Module.finrank ℚ K) ^ ack 32 1) *
        (((2 * Module.finrank ℚ K) ^ ack 32 1 * T).sqrt + 1) ^ Module.finrank ℤ W.toAffine.Point : ℕ) := by
  have hdim : A.dim = 1 := h.1
  obtain ⟨-, h2⟩ := hG K A m c
  have hB := h2 (Module.finrank ℤ W.toAffine.Point) T ⊤ (rank_le_finrank_of_model h ⊤)
  have hset : {P ∈ (⊤ : AddSubgroup (RationalPoint A)) | c.canon P ≤ (T : ℝ)} =
      {P : RationalPoint A | c.canon P ≤ (T : ℝ)} := by
    ext P; simp
  rw [hset, hdim] at hB
  exact hB

/-- **The height gap for every elliptic curve over `K`**, from `HeightGap` and the named construction `WeierstrassAbelian K`:
each elliptic `W` has a model `A` on which, for every embedding, the points of canonical height at most `T` number at most
`B (⌊√(BT)⌋ + 1)^(rank W(K))`. -/
theorem heightGap_of_weierstrassAbelian (hG : HeightGap) (hW : WeierstrassAbelian K) (W : WeierstrassCurve K)
    [W.IsElliptic] :
    ∃ A : AbelianVariety K, IsWeierstrassModel A W ∧ AddGroup.FG (RationalPoint A) ∧
      ∀ (m : ℕ) (c : Embedding A m) (T : ℕ), {P : RationalPoint A | c.canon P ≤ (T : ℝ)}.encard ≤
        (((2 * Module.finrank ℚ K) ^ ack 32 1) *
          (((2 * Module.finrank ℚ K) ^ ack 32 1 * T).sqrt + 1) ^ Module.finrank ℤ W.toAffine.Point : ℕ) := by
  obtain ⟨A, hA⟩ := hW W inferInstance
  exact ⟨A, hA, fg_rationalPoint hA, fun m c T => heightGap_rationalPoint hG hA c T⟩

end RH.InputJoins.MordellWeilInput

#print axioms RH.InputJoins.MordellWeilInput.fg_of_addEquiv
#print axioms RH.InputJoins.MordellWeilInput.rank_le_finrank_of_addEquiv
#print axioms RH.InputJoins.MordellWeilInput.fg_rationalPoint
#print axioms RH.InputJoins.MordellWeilInput.rank_le_finrank_of_model
#print axioms RH.InputJoins.MordellWeilInput.rank_rationalPoint
#print axioms RH.InputJoins.MordellWeilInput.heightGap_rationalPoint
#print axioms RH.InputJoins.MordellWeilInput.heightGap_of_weierstrassAbelian
#print axioms WeierstrassCurve.Affine.fg_point_of_numberField
