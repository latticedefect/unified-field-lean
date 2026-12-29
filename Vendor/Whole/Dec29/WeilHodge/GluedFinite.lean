import Vendor.FLT.P2M.Sol.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued

/-!
# The FLT tree's curve model over a finite field: proper, smooth of relative dimension one, points are places

Tom, 2026-12-29: "wire it up". The geometric half of the join of `H¹` to `x² − a x + q` needs an elliptic curve over `𝔽_q`
as a scheme to which AxiomMath's `weil_conjectures` applies. The FLT tree glues one: for a function field `L / K` and a
transcendental `t`, `AlgebraicCurve.CurveModel.glued K t` is the pushout of `Spec` of the integral closures of `K[t]` and
`K[t⁻¹]` in `L` (`Vendor/FLT/Definitions/Def_AlgebraicCurve_CurveModelConstruction.lean`). Its public theorems need
`CharZero K` (`isProper_gluedToBase`, `smoothOfRelativeDimension_one_gluedToBase`) or `Infinite K`
(`AlgebraicCurve.CurveModel.isProper_smooth_places_affineCover_glued`). In that theorem's proof (the FLT tree's P2M
solution file) properness, smoothness and the dictionary closed points ↔ places are proved for every perfect `K` with
`L / K(t)` finite separable, by private lemmas; `Infinite K` enters only the fourth clause (finite sets of points lie in
one affine open). Here the three clauses are stated publicly for every perfect field, so for every finite field, by the
private lemmas by name (Batteries' `open private`).

* **`glued_isProper_smooth_places`**: `glued K t → Spec K` is proper and smooth of relative dimension `1`, and closed
  points are in bijection with the places of `L / K`, the stalk at a point being the valuation ring of its place;
* `glued_finite`: the same over a finite field.

Not here (for `L` the function field of a Weierstrass curve `W` over `𝔽_q`, `t = x`): `L / 𝔽_q(x)` finite separable as
`IntermediateField` data (P2M's `hasse_elliptic_curve` solution proves it for `RatFunc` privately), `GeometricallyIrreducible`
of `gluedToBase`, and `#Hom_{𝔽_q}(Spec 𝔽_{qᵐ}, glued) = #W(𝔽_{qᵐ})` (the port's `natCard_fieldValuedPoints`,
`#X(K) = Σ_{deg x ∣ ν} deg x`, with residue degrees of places and P2M's place count of `W`): see `WeilHodge.lean`'s
`IsWeierstrassModel`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IntermediateField AlgebraicCurve

open private P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.isProper_gluedToBase_of_isSeparable
  P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.S7A8SM.smoothOfRelativeDimension_one_gluedToBase'
  P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.finiteDimensional_adjoin_inv
  P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.isSeparable_adjoin_inv
  P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.S7bP.exists_placeOfPoint_glued
  from Vendor.FLT.P2M.Sol.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued

namespace RH.WeilHodge

universe u

/-- **The FLT tree's curve model over every perfect field.** For a field extension `L / K`, `K` perfect, and a
transcendental `t ∈ L` with `L / K(t)` finite separable: `glued K t → Spec K` is proper and smooth of relative
dimension `1`, and its closed points are in bijection with the places of `L / K`, the stalk at each point being the
valuation ring of its place. No `Infinite K`, no `CharZero K`. -/
theorem glued_isProper_smooth_places (K : Type u) [Field K] [PerfectField K] {L : Type u} [Field L] [Algebra K L]
    (t : L) [Fact (t ≠ 0)] (ht : Transcendental K t) [FiniteDimensional K⟮t⟯ L] [Algebra.IsSeparable K⟮t⟯ L] :
    IsProper (CurveModel.gluedToBase K t) ∧
    SmoothOfRelativeDimension 1 (CurveModel.gluedToBase K t) ∧
    (∃ P : closedPoints (CurveModel.glued K t) → Place K L, Function.Bijective P ∧
      ∀ x : closedPoints (CurveModel.glued K t),
        (((CurveModel.gluedFunctionFieldEquiv K t).symm : (CurveModel.glued K t).functionField ≃+* L).toRingHom.comp
            (algebraMap ((CurveModel.glued K t).presheaf.stalk x.1) (CurveModel.glued K t).functionField)).range =
          (P x).toValuationSubring.toSubring) := by
  have := P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.finiteDimensional_adjoin_inv K t
  have := P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.isSeparable_adjoin_inv K t
  exact ⟨P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.isProper_gluedToBase_of_isSeparable
      K t,
    P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.S7A8SM.smoothOfRelativeDimension_one_gluedToBase'
      K t ht,
    P2MW.S_AlgebraicCurve_CurveModel_isProper_smooth_places_affineCover_glued.S7bP.exists_placeOfPoint_glued K t ht⟩

/-- **Over a finite field**: the curve model of a function field over `𝔽_q` with a separating transcendental `t` is
proper and smooth of relative dimension `1`, its closed points the places. -/
theorem glued_finite (K : Type u) [Field K] [Finite K] {L : Type u} [Field L] [Algebra K L]
    (t : L) [Fact (t ≠ 0)] (ht : Transcendental K t) [FiniteDimensional K⟮t⟯ L] [Algebra.IsSeparable K⟮t⟯ L] :
    IsProper (CurveModel.gluedToBase K t) ∧ SmoothOfRelativeDimension 1 (CurveModel.gluedToBase K t) :=
  ⟨(glued_isProper_smooth_places K t ht).1, (glued_isProper_smooth_places K t ht).2.1⟩

end RH.WeilHodge
