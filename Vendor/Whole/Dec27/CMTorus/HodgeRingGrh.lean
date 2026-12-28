import Vendor.Whole.Dec27.CMTorus.HodgeRing
import Lib.Cohomology.Hodge.HodgeSite

/-!
# The ring of `Eⁿ` is grh-compact's Hodge coefficient at the test `(ℂ, ℂ²ⁿ)`

grh-compact's Hodge cohomology (`Lib/Cohomology/Hodge/HodgeSite.lean`) has as coefficient the functor
`exteriorAlg : (A, A^ι) ↦ ⋀_A A^ι` on test pairs. Its cup product is the product of that algebra (`mulPairing`), and
`HodgeTest.formBasis` is the basis of ordered wedges of the coordinate vectors. The point classes of
`Lib/Cohomology/Hodge/PointClass.lean` have local coefficient `volumeForm` = the top wedge `dT₁ ∧ ⋯ ∧ dT_d`
(`Lib/Cohomology/Hodge/GrothendieckSymbol.lean`). `IsPointSum.cup_pointClass`, `cl(z) × cl(w) = cl(z, w)`
(`Lib/Cohomology/PointClass/PointClassProduct.lean`), rests on the Künneth step of `Lib/Cohomology/Hodge/Kunneth.lean`,
where two `formBasis` wedges on disjoint index sets multiply by `ExteriorAlgebra.basis_mul_of_disjoint`.

At the test `(ℂ, ℂ²ⁿ)` with index `Fin (n + n)` (the coordinates `dx₁ … dxₙ dy₁ … dyₙ` of `Eⁿ`) that coefficient is
literally the ring `Λ n` of `HodgeRing`, its `formBasis` is the basis `bas n` wedged, and the point class `∏ᵢ dxᵢ dyᵢ`
of `Eⁿ` is, up to sign, the top `formBasis` element.

What this does not identify: grh-compact's `HodgeH` (Ext groups over all test pairs) with the de Rham ring `Λ n` of the
torus. The two theories meet here at the coefficient algebra, its basis and its product rule.
-/

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open ExteriorAlgebra

variable (n : ℕ)

/-- grh-compact's test pair `(ℂ, ℂ^{Fin (n+n)})`. -/
def test : HodgeTest ℂ := ⟨CommAlgCat.of ℂ ℂ, Fin (n + n)⟩

/-- **grh-compact's Hodge coefficient at `(ℂ, ℂ²ⁿ)` is the ring `Λ n` of `Eⁿ`.** -/
theorem exteriorAlg_test : ((@exteriorAlg ℂ _).obj (test n) : Type) = Λ n := rfl

/-- **grh-compact's `formBasis` at `(ℂ, ℂ²ⁿ)` is the wedge basis of `bas n`.** -/
theorem formBasis_test (s : Finset (Fin (n + n))) :
    ((test n).formBasis s : Λ n) = (bas n).ExteriorAlgebra s := rfl

/-- **The point class of `Eⁿ` is, up to sign, grh-compact's top `formBasis` element at `(ℂ, ℂ²ⁿ)`**, the coefficient
`dx₁ ∧ ⋯ ∧ dyₙ` that `volumeForm` gives the symbol class `[dT/T]` in degree `2n`. -/
theorem pointClass_eq_formBasis : ∃ u : ℤˣ, pointClass n = u • ((test n).formBasis Finset.univ : Λ n) :=
  pointClass_eq_sign_top n

/-- **Künneth for the factor classes**: two `formBasis` wedges on disjoint index sets multiply to the signed wedge of
the union. This is the step `Lib/Cohomology/Hodge/Kunneth.lean` uses for `cl(z) × cl(w)`; in `Λ n` it is the
product of the point classes of the factors. -/
theorem formBasis_mul_disjoint {a b : ℕ} (s : Set.powersetCard (Fin (n + n)) a) (t : Set.powersetCard (Fin (n + n)) b)
    (h : Disjoint s.val t.val) :
    ((test n).formBasis s.1 * (test n).formBasis t.1 : Λ n) =
      (Set.powersetCard.permOfDisjoint h).sign • ((test n).formBasis (Set.powersetCard.disjUnion h).1 : Λ n) :=
  ExteriorAlgebra.basis_mul_of_disjoint (bas n) s t h

/-- **The point class of `Eⁿ` is not zero**, read off grh-compact's basis. -/
theorem pointClass_ne_zero_formBasis : pointClass n ≠ 0 := by
  obtain ⟨u, hu⟩ := pointClass_eq_formBasis n
  rw [hu]
  intro h0
  exact (bas n).ExteriorAlgebra.ne_zero Finset.univ ((smul_eq_zero_iff_eq u).1 h0)

end RH.CMTorus.HodgeRing
