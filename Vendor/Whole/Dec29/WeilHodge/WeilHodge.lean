import Vendor.Whole.Dec29.WeilRH.WeilRH
import Vendor.Whole.Dec29.WeilHodge.PowerSums
import Vendor.Whole.Dec28.FrobeniusCount.FixedPoints

/-!
# `H¹` of an elliptic curve: the port's Frobenius roots are the tree's `x² − a x + q`

Tom, 2026-12-29: "wire it up". AxiomMath's `weil_conjectures` (`RH.WeilDischarge.weilConjectures`, Deligne, through the
`ℓ`-adic cohomology of `Ports/AxiomWeil`) gives every smooth proper geometrically irreducible curve `V` over a finite field
`F` Weil multisets `A i` (`RH.WeilDischarge.WeilMultisets`): `A i` is the image in `ℂ` of the eigenvalues of Frobenius
on `H^i(V_{F̄}, ℚ_ℓ)`. The tree's Frobenius of an elliptic curve `W` over `𝔽_q` is the quadratic `x² − a x + q`
(`RH.FrobeniusCount.frobenius_charPoly_ap`; the model `RH.CMTorus.HodgeRing.frob`). Here the two are joined.

* **`curve_count`**: for a curve, `#V(E) = 1 − Σ_{α ∈ A 1} α^m + q^m` (`A 0 = {1}`, `A 2 = {q}` by `RH.WeilRH.top_eq`);
* **`weilH1_unique`**: `A 1` is an invariant of `V`: any two systems of Weil multisets of a curve have the same `A 1`
  (power sums fix a multiset of nonzero numbers, `RH.WeilHodge.multiset_eq_of_powerSum_eq`, and `‖α‖ = √q ≠ 0`);
* **`weilH1_eq_frobRoots_of_counts`**: a curve with the point counts `qⁿ + 1 − s_n(a, q)` has `A 1` the root multiset of
  `x² − a x + q`; **`weilH1_eq_frobRoots_of_genus_one`**: for `#A 1 = 2` the counts over `𝔽_q`, `𝔽_{q²}` suffice;
* `IsWeierstrassModel p W V`: `V` has as many points as `W` over Mathlib's extension `𝔽_{qᵐ}` of each degree;
  **`weil_H1_eq_curveRoots`**: for every such smooth proper geometrically irreducible curve, the port's `H¹` Frobenius
  multiset is `curveRoots W`, the roots of `x² − a x + q` with `a` the FLT tree's `traceOfFrobenius`;
  `weil_H1_genus_one`: the same from the genus and two counts;
* **`weil_H1_frobenius`**: over `𝔽_p`, `∏_{α ∈ A 1} (x − α) = x² − a_p x + p`, the polynomial that kills the Frobenius
  `π` of `W(𝔽̄_p)` (`WeilPos.frobenius_charPoly` with `t = a_p`, `RH.FrobeniusCount.frobeniusTrace_eq_traceOfFrobenius`);
* `hasse_of_model`: the port's Deligne bound, read through a model, is Hasse's `a² ≤ 4q`.

Not here: a model. The tree has no `Over (Spec 𝔽_q)` built from a Weierstrass equation with `GeometricallyIrreducible`,
`IsProper`, `SmoothOfRelativeDimension 1` and the point comparison; `IsWeierstrassModel` names that input. Not in
`Vendor.lean`: it imports the AxiomWeil port (see `Dec28/WeilDischarge/WeilDischarge.lean`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open RH.WeilDischarge

namespace RH.WeilHodge

/-! ## The trace formula of a curve -/

section Curve

variable {F : Type} [Finite F] [Field F]

/-- Every degree `m ≥ 1` has an extension of `F` (Mathlib's `FiniteField.Extension`). -/
theorem exists_extension (m : ℕ) (hm : 1 ≤ m) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E), Module.finrank F E = m := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : NeZero m := ⟨by omega⟩
  exact ⟨FiniteField.Extension F (ringChar F) m, inferInstance, inferInstance, inferInstance,
    FiniteField.finrank_extension F (ringChar F) m⟩

/-- **The trace formula of a curve**: `#V(E) = 1 − Σ_{α ∈ A 1} α^m + q^m` over an extension `E` of degree `m`. -/
theorem curve_count {V : Over (Spec (.of F))} {A : ℕ → Multiset ℂ} (hA : WeilMultisets F V 1 A)
    (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] :
    (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ V) : ℂ) =
      1 - ((A 1).map (· ^ Module.finrank F E)).sum + (Nat.card F : ℂ) ^ Module.finrank F E := by
  rw [hA.2.2 E, RH.WeilRH.sum_Iic_split le_rfl, hA.1, RH.WeilRH.top_eq hA]
  have hIoo : Finset.Ioo 0 (2 * 1) = {1} := by decide
  rw [hIoo, Finset.sum_singleton]
  simp only [pow_zero, Multiset.map_singleton, one_pow, Multiset.sum_singleton, mul_one, pow_one, neg_one_mul]
  ring

/-- `0` is not a Frobenius root on `H¹`: `‖α‖ = √q > 0`. -/
theorem zero_notMem_h1 {V : Over (Spec (.of F))} {A : ℕ → Multiset ℂ} (hA : WeilMultisets F V 1 A) :
    (0 : ℂ) ∉ A 1 := by
  intro h
  have h0 := ((hA.2.1 1 (by norm_num)).2.2 0 h).2
  rw [norm_zero] at h0
  have hq : (0 : ℝ) < ((Nat.card F ^ 1 : ℕ) : ℝ) := by exact_mod_cast pow_pos Nat.card_pos 1
  exact (Real.sqrt_pos.2 hq).ne' (by exact_mod_cast h0.symm)

/-- The power sums of `A 1` are read off the point counts. -/
theorem powerSum_h1 {V : Over (Spec (.of F))} {A : ℕ → Multiset ℂ} (hA : WeilMultisets F V 1 A)
    (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] :
    ((A 1).map (· ^ Module.finrank F E)).sum =
      1 + (Nat.card F : ℂ) ^ Module.finrank F E -
        (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ V) : ℂ) := by
  rw [curve_count hA E]
  ring

/-- **`A 1` is an invariant of the curve**: any two systems of Weil multisets of `V` have the same `H¹` multiset. -/
theorem weilH1_unique {V : Over (Spec (.of F))} {A B : ℕ → Multiset ℂ} (hA : WeilMultisets F V 1 A)
    (hB : WeilMultisets F V 1 B) : A 1 = B 1 := by
  refine multiset_eq_of_powerSum_eq (zero_notMem_h1 hA) (zero_notMem_h1 hB) fun n hn => ?_
  obtain ⟨E, _, _, _, hE⟩ := exists_extension (F := F) n hn
  rw [← hE, powerSum_h1 hA E, powerSum_h1 hB E]

/-- **A curve with the point counts of `x² − a x + q` has `H¹` the roots of `x² − a x + q`.** -/
theorem weilH1_eq_frobRoots_of_counts {V : Over (Spec (.of F))} {A : ℕ → Multiset ℂ} (hA : WeilMultisets F V 1 A)
    (a : ℤ)
    (hcount : ∀ n : ℕ, 1 ≤ n → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      Module.finrank F E = n ∧
      (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ V) : ℂ) =
        (Nat.card F : ℂ) ^ n + 1 - (RH.CurveZeta.powerSum a (Nat.card F) n : ℂ)) :
    A 1 = frobRoots a (Nat.card F) := by
  have hq : ((Nat.card F : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  refine eq_frobRoots_of_powerSum (zero_notMem_h1 hA) hq fun n hn => ?_
  obtain ⟨E, _, _, _, hE, hc⟩ := hcount n hn
  rw [← hE, powerSum_h1 hA E, hc, hE]
  ring

/-- **Genus one and two counts.** If `#A 1 = 2` and the counts over the extensions of degree `1` and `2` are
`q + 1 − a` and `q² + 1 − (a² − 2q)`, then `A 1` is the root multiset of `x² − a x + q`. -/
theorem weilH1_eq_frobRoots_of_genus_one {V : Over (Spec (.of F))} {A : ℕ → Multiset ℂ}
    (hA : WeilMultisets F V 1 A) (hg : Multiset.card (A 1) = 2) (a : ℤ)
    (E₁ : Type) [Field E₁] [Algebra F E₁] [FiniteDimensional F E₁] (h₁ : Module.finrank F E₁ = 1)
    (hc₁ : (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E₁) ⟶ V) : ℂ) =
      (Nat.card F : ℂ) + 1 - a)
    (E₂ : Type) [Field E₂] [Algebra F E₂] [FiniteDimensional F E₂] (h₂ : Module.finrank F E₂ = 2)
    (hc₂ : (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E₂) ⟶ V) : ℂ) =
      (Nat.card F : ℂ) ^ 2 + 1 - ((a : ℂ) ^ 2 - 2 * (Nat.card F : ℂ))) :
    A 1 = frobRoots a (Nat.card F) := by
  refine eq_frobRoots_of_card_two hg ?_ ?_
  · have h := powerSum_h1 hA E₁
    rw [h₁, hc₁] at h
    rw [h]
    ring
  · have h := powerSum_h1 hA E₂
    rw [h₂, hc₂] at h
    rw [h]
    push_cast
    ring

end Curve

/-! ## An elliptic curve -/

section Elliptic

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

/-- **`V` is a model of the Weierstrass curve `W`**: over Mathlib's extension `𝔽_{qᵐ}` of `k` of each degree `m ≥ 1`
the `𝔽_{qᵐ}`-points of `V` over `k` are as many as the points of `W`, the point at infinity included. -/
def IsWeierstrassModel (p : ℕ) [Fact p.Prime] [CharP k p] (W : WeierstrassCurve k) (V : Over (Spec (.of k))) :
    Prop :=
  ∀ (m : ℕ) [NeZero m],
    Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap k (FiniteField.Extension k p m)) ⟶ V) =
      Nat.card (W.baseChange (FiniteField.Extension k p m)).toAffine.Point

variable (W : WeierstrassCurve k) [W.IsElliptic] (V : Over (Spec (.of k)))

/-- The power sums of `A 1` of a model are those of the curve's roots. -/
theorem powerSum_h1_model (hV : IsWeierstrassModel p W V) {A : ℕ → Multiset ℂ} (hA : WeilMultisets k V 1 A)
    (m : ℕ) [NeZero m] : ((A 1).map (· ^ m)).sum = ((curveRoots W).map (· ^ m)).sum := by
  have h := powerSum_h1 hA (FiniteField.Extension k p m)
  rw [FiniteField.finrank_extension, hV m, curveRoots_count W m] at h
  rw [h]
  ring

/-- **The `H¹` Frobenius roots of a model of `W` are the roots of the tree's `x² − a x + q`.** For every smooth proper
geometrically irreducible curve `V` over `k` with the point counts of `W`, every system of Weil multisets has
`A 1 = curveRoots W`, and one exists (AxiomMath's `weil_conjectures`). -/
theorem weil_H1_eq_curveRoots [GeometricallyIrreducible V.hom] [IsProper V.hom] [SmoothOfRelativeDimension 1 V.hom]
    (hV : IsWeierstrassModel p W V) :
    (∃ A : ℕ → Multiset ℂ, WeilMultisets k V 1 A ∧ A 1 = curveRoots W) ∧
      ∀ A : ℕ → Multiset ℂ, WeilMultisets k V 1 A → A 1 = curveRoots W := by
  have key : ∀ A : ℕ → Multiset ℂ, WeilMultisets k V 1 A → A 1 = curveRoots W := fun A hA =>
    multiset_eq_of_powerSum_eq (zero_notMem_h1 hA) (curveRoots_ne_zero W) fun n hn => by
      have : NeZero n := ⟨by omega⟩
      exact powerSum_h1_model W V hV hA n
  obtain ⟨A, hA⟩ := weilConjectures k V 1
  exact ⟨⟨A, hA, key A hA⟩, key⟩

/-- **Genus one and two counts.** If `#A 1 = 2` and `V` has the points of `W` over `𝔽_q` and `𝔽_{q²}`, then
`A 1 = curveRoots W`. -/
theorem weil_H1_genus_one {A : ℕ → Multiset ℂ} (hA : WeilMultisets k V 1 A) (hg : Multiset.card (A 1) = 2)
    (h₁ : Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap k (FiniteField.Extension k p 1)) ⟶ V) =
      Nat.card (W.baseChange (FiniteField.Extension k p 1)).toAffine.Point)
    (h₂ : Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap k (FiniteField.Extension k p 2)) ⟶ V) =
      Nat.card (W.baseChange (FiniteField.Extension k p 2)).toAffine.Point) :
    A 1 = curveRoots W := by
  refine eq_frobRoots_of_card_two hg ?_ ?_
  · have h := powerSum_h1 hA (FiniteField.Extension k p 1)
    rw [FiniteField.finrank_extension, h₁, curveRoots_count W 1, frobRoots_powerSum] at h
    rw [h]
    simp only [RH.CurveZeta.powerSum, pow_one]
    ring
  · have h := powerSum_h1 hA (FiniteField.Extension k p 2)
    rw [FiniteField.finrank_extension, h₂, curveRoots_count W 2, frobRoots_powerSum] at h
    rw [h]
    simp only [RH.CurveZeta.powerSum]
    push_cast
    ring

/-- **Hasse from Deligne, through a model**: the port's bound `‖α‖ = √q` on `A 1` gives `a² ≤ 4q`. -/
theorem hasse_of_model [GeometricallyIrreducible V.hom] [IsProper V.hom] [SmoothOfRelativeDimension 1 V.hom]
    (hV : IsWeierstrassModel p W V) : W.traceOfFrobenius ^ 2 ≤ 4 * (Nat.card k : ℤ) := by
  obtain ⟨⟨A, hA, hA1⟩, -⟩ := weil_H1_eq_curveRoots W V hV
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots W.traceOfFrobenius (Nat.card k)
  have hr : A 1 = {α, β} := hA1.trans (frobRoots_eq hs hm)
  have hnorm : ∀ z ∈ A 1, ‖z‖ = √(Nat.card k : ℝ) := fun z hz => by
    have h := ((hA.2.1 1 (by norm_num)).2.2 z hz).2
    rw [h]
    ring_nf
  have hα := hnorm α (by rw [hr]; simp)
  have hβ := hnorm β (by rw [hr]; simp)
  have hq : (0 : ℝ) ≤ Nat.card k := Nat.cast_nonneg _
  -- `a = α + β`, `|a| ≤ ‖α‖ + ‖β‖ = 2√q`
  have ha : ‖((W.traceOfFrobenius : ℤ) : ℂ)‖ ≤ 2 * √(Nat.card k : ℝ) := by
    rw [← hs]
    calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
      _ = 2 * √(Nat.card k : ℝ) := by rw [hα, hβ]; ring
  rw [Complex.norm_intCast] at ha
  have h2 : ((W.traceOfFrobenius : ℝ)) ^ 2 ≤ 4 * (Nat.card k : ℝ) := by
    have h0 : 0 ≤ |(W.traceOfFrobenius : ℝ)| := abs_nonneg _
    have hs2 := Real.sq_sqrt hq
    nlinarith [sq_abs (W.traceOfFrobenius : ℝ), mul_self_le_mul_self h0 ha]
  exact_mod_cast h2

end Elliptic

/-! ## The Frobenius of `W(𝔽̄_p)` -/

section Frobenius

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (V : Over (Spec (.of (ZMod p))))

/-- **The characteristic polynomial of Frobenius on `H¹` of a model kills the Frobenius of `W(𝔽̄_p)`.** For every
smooth proper geometrically irreducible model `V` of `W` over `𝔽_p` and every system of Weil multisets,
`∏_{α ∈ A 1} (x − α) = x² − a_p x + p`, and `π² − a_p π + p = 0` on `W(K)` for every algebraically closed `K ⊇ 𝔽_p`. -/
theorem weil_H1_frobenius [GeometricallyIrreducible V.hom] [IsProper V.hom] [SmoothOfRelativeDimension 1 V.hom]
    (hV : IsWeierstrassModel p W V) {A : ℕ → Multiset ℂ} (hA : WeilMultisets (ZMod p) V 1 A)
    (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod p) K] [IsAlgClosed K] [Algebra.IsAlgebraic (ZMod p) K] :
    ((A 1).map (fun z => Polynomial.X - C z)).prod = frobPoly W.traceOfFrobenius p ∧
      WeilPos.frobeniusPoint K W * WeilPos.frobeniusPoint K W -
          (W.traceOfFrobenius : AddMonoid.End (W.baseChange K).toAffine.Point) * WeilPos.frobeniusPoint K W +
        ((p : ℤ) : AddMonoid.End (W.baseChange K).toAffine.Point) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [(weil_H1_eq_curveRoots W V hV).2 A hA, curveRoots, prod_frobRoots, Nat.card_zmod]
  · have h := WeilPos.frobenius_charPoly K W
    rw [ZMod.card, RH.FrobeniusCount.frobeniusTrace_eq_traceOfFrobenius] at h
    exact h

end Frobenius

end RH.WeilHodge
