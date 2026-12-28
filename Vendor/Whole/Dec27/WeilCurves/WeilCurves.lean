import Theorems.Thm_RH_P2M_WeilConjectures_weil_conjectures_curves
import Vendor.Whole.Nov12.ZetaCounts
import Vendor.Whole.Nov10.WireWeil.WireWeil

/-!
# The Weil conjectures for curves in the LeanEval form, from the tree's own proof

The tree's statement `WeilConjecturesStatement` (the LeanEval problem `weil_conjectures`, four verbatim copies in
`Vendor/Whole/Nov07`) is taken as a hypothesis `hW` by `test_ramanujan_of_weil`, `test_ramanujan_of_pointCount`,
`test_ramanujan_of_weil_kummer` and the `WireWeil` doors `eichlerCorrespondence_of_weil_pointCount`,
`eichlerCorrespondence_of_tate_lefschetz`. Each uses it only as `hW F X 1`: for a curve.

For a curve the tree has a proof: `RH.P2M.WeilConjectures.weil_conjectures_curves` (the Prove2me solution, vendored at our
pin), for a smooth projective geometrically irreducible curve over a finite field, in terms of its zeta function
`exp(∑ N_m T^m / m)`, with `N_m` the number of `k`-morphisms `Spec 𝔽_{q^m} ⟶ X`.

Here:
* `natCard_over_eq_pointCount`: the LeanEval count `#(Spec E ⟶ X)` over an arbitrary extension `E` of degree `m` is the
  tree's `N_m` (`E` is `k`-isomorphic to Mathlib's chosen `FiniteField.Extension k p m`, both splitting `X^{q^m} − X`);
* `map_ringEquiv_of_prod`, `isIntegral_of_prod`: the reciprocal roots of an integer polynomial `∏ (1 − a T)` are permuted by
  every automorphism of `ℂ` and are algebraic integers;
* `weilConjectures_curve`: the LeanEval body at `d = 1`, for a projective curve, with `A = ({1}, α₁, {q})`;
* the five consumers with `hW` replaced by projectivity of `X`.

The one difference from `hW F X 1` is the hypothesis: `IsProjectiveOver` (a closed immersion into `ℙᴺ_k`) where the LeanEval
statement has `IsProper`. Every proper curve over a field is projective; that theorem is not in the tree.
-/

open CategoryTheory AlgebraicGeometry Polynomial Filter

namespace RH.WeilCurves

section Points

variable {k : Type} [Field k]

/-- A point of `X` over `L` in the `Over` category is a `k`-morphism `Spec L ⟶ X`. -/
theorem natCard_over_eq_pointsOver (X : Over (Spec (.of k))) (L : Type) [CommRing L] [Algebra k L] :
    Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap k L) ⟶ X) =
      WeilConjectures.pointsOver X.hom L := by
  unfold WeilConjectures.pointsOver
  refine Nat.card_congr
    { toFun := fun g => ⟨g.left, by simpa using Over.w g⟩
      invFun := fun x => Over.homMk x.1 (by simpa using x.2)
      left_inv := fun g => by ext; rfl
      right_inv := fun x => rfl }

/-- `Spec` of a `k`-algebra isomorphism commutes with the structure morphisms. -/
theorem spec_algEquiv_comp {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (φ : A ≃ₐ[k] B) :
    Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => φ.commutes x

/-- The number of `L`-points does not change under a `k`-algebra isomorphism `L ≃ L'`. -/
theorem pointsOver_congr {X : Scheme} (f : X ⟶ Spec (.of k)) {L L' : Type} [CommRing L] [CommRing L']
    [Algebra k L] [Algebra k L'] (e : L ≃ₐ[k] L') :
    WeilConjectures.pointsOver f L = WeilConjectures.pointsOver f L' := by
  unfold WeilConjectures.pointsOver
  have hid : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (φ : A ≃ₐ[k] B),
      Spec.map (CommRingCat.ofHom (φ.symm : B →+* A)) ≫ Spec.map (CommRingCat.ofHom (φ : A →+* B)) = 𝟙 _ := by
    intro A B _ _ _ _ φ
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (φ.symm : B →+* A).comp (φ : A →+* B) = RingHom.id A from RingHom.ext fun x => φ.symm_apply_apply x]
    exact Spec.map_id _
  refine Nat.card_congr
    { toFun := fun x => ⟨Spec.map (CommRingCat.ofHom (e : L →+* L')) ≫ x.1, by
        rw [Category.assoc, x.2, spec_algEquiv_comp e]⟩
      invFun := fun x => ⟨Spec.map (CommRingCat.ofHom (e.symm : L' →+* L)) ≫ x.1, by
        rw [Category.assoc, x.2, spec_algEquiv_comp e.symm]⟩
      left_inv := fun x => Subtype.ext <| by
        simp only
        rw [← Category.assoc, show Spec.map (CommRingCat.ofHom (e.symm : L' →+* L)) ≫
            Spec.map (CommRingCat.ofHom (e : L →+* L')) = 𝟙 _ from hid e, Category.id_comp]
      right_inv := fun x => Subtype.ext <| by
        simp only
        rw [← Category.assoc, show Spec.map (CommRingCat.ofHom (e : L →+* L')) ≫
            Spec.map (CommRingCat.ofHom (e.symm : L' →+* L)) = 𝟙 _ from by
              simpa using hid e.symm, Category.id_comp] }

/-- A finite extension of degree `m` of a finite field `k` is `k`-isomorphic to Mathlib's chosen
`FiniteField.Extension k p m`: both are splitting fields of `X ^ q ^ m − X` over `k`. -/
noncomputable def algEquivExtension (p : ℕ) [Fact p.Prime] [Finite k] [CharP k p] (E : Type) [Field E]
    [Algebra k E] [FiniteDimensional k E] (m : ℕ) [NeZero m] (hm : Module.finrank k E = m) :
    E ≃ₐ[k] FiniteField.Extension k p m :=
  haveI : Finite E := Module.finite_of_finite k
  letI := Fintype.ofFinite E
  have hcard : Fintype.card E = Nat.card k ^ m := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := k), hm]
  haveI : IsSplittingField k E (X ^ Nat.card k ^ m - X) := hcard ▸ FiniteField.isSplittingField_sub E k
  (IsSplittingField.algEquiv E (X ^ Nat.card k ^ m - X)).trans
    (IsSplittingField.algEquiv (FiniteField.Extension k p m) (X ^ Nat.card k ^ m - X)).symm

/-- **The LeanEval count is the tree's `N_m`.** For a finite extension `E` of the finite field `k`, the number of
`Over`-morphisms `Spec E ⟶ X` is `WeilConjectures.pointCount p X.hom (finrank k E)`. -/
theorem natCard_over_eq_pointCount (p : ℕ) [Fact p.Prime] [Finite k] [CharP k p] (X : Over (Spec (.of k)))
    (E : Type) [Field E] [Algebra k E] [FiniteDimensional k E] :
    Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap k E) ⟶ X) =
      WeilConjectures.pointCount p X.hom (Module.finrank k E) := by
  have hm : 0 < Module.finrank k E := Module.finrank_pos
  haveI : NeZero (Module.finrank k E) := ⟨hm.ne'⟩
  rw [natCard_over_eq_pointsOver, WeilConjectures.pointCount, dif_neg hm.ne']
  exact pointsOver_congr X.hom (algEquivExtension p E _ rfl)

end Points

section Roots

/-- The roots of `∏_{a ∈ s} (1 − a T)` are the inverses of `s`, when no `a` is `0`. -/
theorem roots_prod_one_sub {s : Multiset ℂ} (hs : ∀ a ∈ s, a ≠ 0) :
    ((s.map fun a => 1 - C a * X).prod).roots = s.map (·⁻¹) := by
  have hfac : ∀ a ∈ s, (1 - C a * X : ℂ[X]) = C (-a) * (X - C a⁻¹) := by
    intro a ha
    have hc : C (-a) * C a⁻¹ = (-1 : ℂ[X]) := by
      rw [← C_mul, neg_mul, mul_inv_cancel₀ (hs a ha), C_neg, C_1]
    calc (1 - C a * X : ℂ[X]) = C (-a) * X - C (-a) * C a⁻¹ := by rw [hc, C_neg]; ring
      _ = C (-a) * (X - C a⁻¹) := by ring
  have hroot : ∀ a ∈ s, ((1 - C a * X : ℂ[X])).roots = {a⁻¹} := by
    intro a ha
    rw [hfac a ha, roots_C_mul _ (neg_ne_zero.2 (hs a ha)), roots_X_sub_C]
  rw [roots_multiset_prod]
  · rw [Multiset.bind_map, Multiset.bind_congr (g := fun a => ({a⁻¹} : Multiset ℂ)) hroot,
      Multiset.bind_singleton]
  · rw [Multiset.mem_map]
    rintro ⟨a, ha, h0⟩
    have := congrArg (eval 0) h0
    simp at this

/-- **Galois stability.** If `∏_{a ∈ s} (1 − a T)` has integer coefficients and no `a` is `0`, then every ring
automorphism `φ` of `ℂ` permutes `s`. -/
theorem map_ringEquiv_of_prod {P : ℤ[X]} {s : Multiset ℂ} (hs : ∀ a ∈ s, a ≠ 0)
    (h : P.map (Int.castRingHom ℂ) = (s.map fun a => 1 - C a * X).prod) (φ : ℂ ≃+* ℂ) : s.map φ = s := by
  have hφs : ∀ a ∈ s.map φ, a ≠ 0 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact (map_ne_zero φ).2 (hs b hb)
  have hP : ((s.map φ).map fun a => 1 - C a * X).prod = (s.map fun a => 1 - C a * X).prod := by
    have := congrArg (Polynomial.map (φ : ℂ →+* ℂ)) h
    rw [Polynomial.map_map, show (φ : ℂ →+* ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _, h, Polynomial.map_multiset_prod, Multiset.map_map] at this
    rw [this, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hr := congrArg Polynomial.roots hP
  rw [roots_prod_one_sub hφs, roots_prod_one_sub hs] at hr
  have := congrArg (Multiset.map (·⁻¹)) hr
  simpa [Multiset.map_map, Function.comp_def] using this

/-- **Integrality.** If `∏_{a ∈ s} (1 − a T)` has integer coefficients and no `a` is `0`, every `a ∈ s` is an algebraic
integer: a root of the reverse of the polynomial, which is monic. -/
theorem isIntegral_of_prod {P : ℤ[X]} {s : Multiset ℂ} (hs : ∀ a ∈ s, a ≠ 0)
    (h : P.map (Int.castRingHom ℂ) = (s.map fun a => 1 - C a * X).prod) {a : ℂ} (ha : a ∈ s) :
    IsIntegral ℤ a := by
  have h0 : P.coeff 0 = 1 := by
    have := congrArg (eval 0) h
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at this
    have hR : (s.map ((eval 0) ∘ fun a => 1 - C a * X)).prod = 1 := by
      rw [Multiset.prod_eq_one]
      intro x hx
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hx
      simp
    rw [hR, ← coeff_zero_eq_eval_zero, coeff_map] at this
    exact_mod_cast (by simpa using this : ((P.coeff 0 : ℤ) : ℂ) = 1)
  have hmonic : P.reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailingCoeff,
      natTrailingDegree_eq_zero.2 (Or.inr (by rw [h0]; exact one_ne_zero)), h0]
  haveI : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero (hs a ha))
  refine ⟨P.reverse, hmonic, ?_⟩
  have hroot : eval₂ (Int.castRingHom ℂ) a⁻¹ P = 0 := by
    rw [← Polynomial.eval_map, h, Polynomial.eval_multiset_prod]
    apply Multiset.prod_eq_zero
    rw [Multiset.map_map, Multiset.mem_map]
    exact ⟨a, ha, by simp [mul_inv_cancel₀ (hs a ha)]⟩
  have := (eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) a⁻¹ P).2 hroot
  rwa [invOf_eq_inv, inv_inv, show Int.castRingHom ℂ = algebraMap ℤ ℂ from RingHom.ext_int _ _] at this

end Roots

/-- **The Weil conjectures for curves, in the LeanEval form.** For a smooth projective geometrically irreducible curve
`X` over a finite field `F`, the body of `WeilConjecturesStatement` at `d = 1` holds, with `A = ({1}, α₁, {q})`: `α₁` the
reciprocal roots of the numerator `P₁` of the zeta function of `RH.P2M.WeilConjectures.weil_conjectures_curves`. -/
theorem weilConjectures_curve (F : Type) [Finite F] [Field F]
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (hproj : WeilConjectures.IsProjectiveOver F X.hom) :
    ∃ A : ℕ → Multiset ℂ, A 0 = {1} ∧
      (∀ i ≤ 2 * 1, A (2 * 1 - i) = (A i).map (Nat.card F ^ 1 / · : ℂ → ℂ) ∧
        (∀ φ : ℂ ≃+* ℂ, (A i).map φ = A i) ∧
        ∀ α ∈ A i, IsIntegral ℤ α ∧ ‖α‖ = √(Nat.card F ^ i)) ∧
      ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
        Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) =
        ∑ i ∈ Finset.Iic (2 * 1), (-1) ^ i * ((A i).map (· ^ Module.finrank F E)).sum := by
  classical
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  obtain ⟨P, α, hPz, hP0, hP2, hP1, -, hdual, hA⟩ :=
    RH.P2M.WeilConjectures.weil_conjectures_curves (ringChar F) F X.left X.hom hproj
  -- the point counts `N_m = 1 + q^m − ∑ α₁^m` (as in `RH.EsTower.WireStacks.pointCount_eq_frobenius`)
  have hcount : ∀ m : ℕ, 0 < m → (WeilConjectures.pointCount (ringChar F) X.hom m : ℂ) =
      1 + (Nat.card F : ℂ) ^ m - ((α 1).map (· ^ m)).sum := by
    intro m hm
    have hEven : (Finset.range (2 * 1 + 1)).filter Even = {0, 2} := by decide
    have hOdd : (Finset.range (2 * 1 + 1)).filter Odd = {1} := by decide
    rw [hEven, hOdd, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton, hP0, hP2] at hPz
    have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hPz
    rw [map_mul, map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe,
      ← Polynomial.polynomial_map_coe, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _,
      (hP1 1 le_rfl le_rfl).1] at h
    have hL : (((1 - Polynomial.X : Polynomial ℤ).map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) *
        (((1 - Polynomial.C ((Nat.card F : ℤ) ^ 1) * Polynomial.X : Polynomial ℤ).map (Int.castRingHom ℂ) :
          Polynomial ℂ) : PowerSeries ℂ) =
        (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) := by
      have hc : ((Nat.card F : Polynomial ℂ) : PowerSeries ℂ) = (Nat.card F : PowerSeries ℂ) := by
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_natCast]
      simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_mul, hc]
    have hR : ((((α 1).map fun a => 1 - Polynomial.C a * Polynomial.X).prod : Polynomial ℂ) : PowerSeries ℂ) =
        ((α 1).map fun a => (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)).prod := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a _ => ?_
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [hL, hR] at h
    exact RHIntake.ZetaCount.count_eq_of_map_zetaOfCounts_mul
      (WeilConjectures.pointCount (ringChar F) X.hom) _ (α 1) h hm
  have hq0 : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨hprod, hne⟩ := hP1 1 le_rfl le_rfl
  refine ⟨fun i => if i = 0 then {1} else if i = 1 then α 1 else if i = 2 then {(Nat.card F : ℂ)} else 0,
    by simp, fun i hi => ?_, fun E _ _ _ => ?_⟩
  · interval_cases i
    · refine ⟨by simp, fun φ => by simp, fun a ha => ?_⟩
      simp only [if_pos, Multiset.mem_singleton] at ha
      subst ha
      exact ⟨isIntegral_one, by simp⟩
    · refine ⟨?_, fun φ => by simpa using map_ringEquiv_of_prod hne hprod φ, fun a ha => ?_⟩
      · simpa using hdual 1 le_rfl le_rfl
      · simp only [show (1 : ℕ) ≠ 0 from one_ne_zero, if_false, if_true] at ha
        refine ⟨isIntegral_of_prod hne hprod ha, ?_⟩
        rw [hA 1 le_rfl le_rfl a ha, Real.sqrt_eq_rpow]
        norm_num
    · refine ⟨by simp [hq0], fun φ => by simp, fun a ha => ?_⟩
      simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, if_false, if_true,
        Multiset.mem_singleton] at ha
      subst ha
      refine ⟨by
        rw [show (Nat.card F : ℂ) = algebraMap ℤ ℂ (Nat.card F : ℤ) by simp]
        exact isIntegral_algebraMap, ?_⟩
      rw [Complex.norm_natCast, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
  · rw [natCard_over_eq_pointCount (ringChar F) X E, hcount _ Module.finrank_pos]
    have hIic : (Finset.Iic (2 * 1) : Finset ℕ) = {0, 1, 2} := by decide
    rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp
    ring

/-! ## The consumers of `WeilConjecturesStatement`, for projective curves, with no hypothesis `hW`

Each proof is its original's (`RHIntake.WeilDeligne.test_ramanujan_of_weil`, `RHIntake.PointCount.test_ramanujan_of_pointCount`,
`RHIntake.WeilKummer.test_ramanujan_of_weil_kummer`, `RH.EsTower.Wire.eichlerCorrespondence_of_weil_pointCount`,
`…_of_tate_lefschetz`) with its one use `hW F X 1` replaced by `weilConjectures_curve F X hproj`, and `IsProper` replaced by
`IsProjectiveOver`. -/

/-- **Ramanujan from the Weil conjectures for curves, unconditional.** For a smooth projective geometrically irreducible
curve `X` over a field with `ℓ` elements there is the Frobenius multiset `A 1`: any `Fr, Ver` on a finite-dimensional `V`
with `Fr Ver = Ver Fr = ℓ` and the eigenvalues of `Fr` in `A 1` give `T = Fr + Ver` real eigenvalues of absolute value at
most `2 √ℓ`. -/
theorem ramanujan_of_weil_curve {ℓ : ℕ} (hℓ : 0 < ℓ)
    (F : Type) [Finite F] [Field F] (hF : Nat.card F = ℓ)
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (hproj : WeilConjectures.IsProjectiveOver F X.hom) :
    ∃ A : ℕ → Multiset ℂ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (Fr Ver : Module.End ℂ V), Fr * Ver = (ℓ : Module.End ℂ V) → Ver * Fr = (ℓ : Module.End ℂ V) →
      (∀ α : ℂ, Module.End.HasEigenvalue Fr α → α ∈ A 1) →
      ∀ a : ℂ, Module.End.HasEigenvalue (Fr + Ver) a → a.im = 0 ∧ |a.re| ≤ 2 * Real.sqrt ℓ := by
  obtain ⟨A, -, hA, -⟩ := weilConjectures_curve F X hproj
  refine ⟨A, fun V _ _ _ Fr Ver hFV hVF hsub a ha => ?_⟩
  have hweil : ∀ α : ℂ, Module.End.HasEigenvalue Fr α → ‖α‖ = Real.sqrt ℓ := by
    intro α hα
    have := ((hA 1 (by norm_num)).2.2 α (hsub α hα)).2
    simpa [hF] using this
  let D : RH.EsTower.ESWeilDatum ℓ :=
    { V := V, Fr := Fr, Ver := Ver, Fr_Ver := hFV, Ver_Fr := hVF, T := Fr + Ver, T_eq := rfl, weil := hweil }
  exact RH.EsTower.ESWeilDatum.hecke_eigenvalue_bound D hℓ a ha

/-- **Ramanujan from a point count, unconditional.** For a smooth projective geometrically irreducible curve `X` over a
field with `ℓ` elements and complex `α k, β k` with `#X(E) = 1 + ℓ^m − ∑_k (α k^m + β k^m)` over some extension `E` of
each degree `m ≥ 1`: `‖α k‖, ‖β k‖ ≤ √ℓ` and `‖α k + β k‖ ≤ 2√ℓ`. -/
theorem ramanujan_of_pointCount_curve {ℓ : ℕ}
    (F : Type) [Finite F] [Field F] (hF : Nat.card F = ℓ)
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (hproj : WeilConjectures.IsProjectiveOver F X.hom) {κ : Type} [Fintype κ] (α β : κ → ℂ)
    (hLef : ∀ m : ℕ, 0 < m → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      Module.finrank F E = m ∧
      (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        1 + (ℓ : ℂ) ^ m - ∑ k, (α k ^ m + β k ^ m)) (k : κ) :
    ‖α k‖ ≤ Real.sqrt ℓ ∧ ‖β k‖ ≤ Real.sqrt ℓ ∧ ‖α k + β k‖ ≤ 2 * Real.sqrt ℓ := by
  classical
  obtain ⟨A, hA0, hA, hcount⟩ := weilConjectures_curve F X hproj
  have hA1 : ∀ x ∈ A 1, ‖x‖ = Real.sqrt ℓ := fun x hx => by
    simpa [hF] using ((hA 1 (by norm_num)).2.2 x hx).2
  have hA2 : A 2 = {(ℓ : ℂ)} := by
    have := (hA 0 (by norm_num)).1
    simpa [hA0, hF] using this
  have hsumA : ∀ n : ℕ, ((A 1).map (· ^ n)).sum = ∑ x : (A 1), (x : ℂ) ^ n := fun n => by
    rw [Finset.sum_eq_multiset_sum]
    exact (congrArg Multiset.sum (Multiset.map_univ (A 1) (· ^ n))).symm
  have hps : ∀ m : ℕ, 0 < m → ∑ k, (α k ^ m + β k ^ m) = ((A 1).map (· ^ m)).sum := by
    intro m hm
    obtain ⟨E, _, _, _, hdeg, hE⟩ := hLef m hm
    have h2 := hcount E
    rw [hdeg] at h2
    have hIic : (Finset.Iic (2 * 1) : Finset ℕ) = {0, 1, 2} := by decide
    rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hA0, hA2] at h2
    have h3 : (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        1 - ((A 1).map (· ^ m)).sum + (ℓ : ℂ) ^ m := by
      rw [h2]; push_cast; simp; ring
    rw [h3] at hE
    linear_combination hE
  have h' : ∀ᶠ n : ℕ in atTop,
      0 ≤ (∑ x : (A 1), (x : ℂ) ^ n - ∑ j : κ ⊕ κ, (Sum.elim α β j) ^ n).re := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib, hps n hn, hsumA]
    simp
  have hb := fun j => Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg
    (a := fun x : (A 1) => (x : ℂ)) (Real.sqrt_nonneg _) (fun x => (hA1 x (Multiset.coe_mem)).le) h' j
  have h1 : ‖α k‖ ≤ Real.sqrt ℓ := by simpa using hb (Sum.inl k)
  have h2 : ‖β k‖ ≤ Real.sqrt ℓ := by simpa using hb (Sum.inr k)
  exact ⟨h1, h2, (norm_add_le _ _).trans (by linarith)⟩

/-- **Ramanujan from the Lefschetz count and the Weil pairing, unconditional.** For a smooth projective geometrically
irreducible curve `X` over a field with `ℓ` elements, `Fr, Ver` on `V` with `Fr Ver = Ver Fr = ℓ`, the count
`#X(E) = 1 + ℓ^m − ∑ λ^m` over the roots `λ` of the characteristic polynomial of `Fr`, and those roots stable under
`λ ↦ ℓ/λ`: every eigenvalue of `Fr + Ver` is real of absolute value at most `2 √ℓ`. -/
theorem ramanujan_of_weil_kummer_curve {ℓ : ℕ} (hℓ : 0 < ℓ)
    (F : Type) [Finite F] [Field F] (hF : Nat.card F = ℓ)
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (hproj : WeilConjectures.IsProjectiveOver F X.hom)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Fr Ver : Module.End ℂ V) (hFV : Fr * Ver = (ℓ : Module.End ℂ V)) (hVF : Ver * Fr = (ℓ : Module.End ℂ V))
    (hLef : ∀ m : ℕ, 0 < m → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      Module.finrank F E = m ∧
      (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        1 + (ℓ : ℂ) ^ m - (((LinearMap.charpoly Fr).roots).map (· ^ m)).sum)
    (hdual : ((LinearMap.charpoly Fr).roots).map (fun z => (ℓ : ℂ) / z) = (LinearMap.charpoly Fr).roots) :
    ∀ a : ℂ, Module.End.HasEigenvalue (Fr + Ver) a → a.im = 0 ∧ |a.re| ≤ 2 * Real.sqrt ℓ := by
  classical
  obtain ⟨A, hA0, hA, hcount⟩ := weilConjectures_curve F X hproj
  set e := (LinearMap.charpoly Fr).roots with he
  have hsq : (0 : ℝ) ≤ Real.sqrt ℓ := Real.sqrt_nonneg _
  have hA1 : ∀ x ∈ A 1, ‖x‖ = Real.sqrt ℓ := fun x hx => by
    simpa [hF] using ((hA 1 (by norm_num)).2.2 x hx).2
  have hA2 : A 2 = {(ℓ : ℂ)} := by
    have := (hA 0 (by norm_num)).1
    simpa [hA0, hF] using this
  have hps : ∀ m : ℕ, 0 < m → (e.map (· ^ m)).sum = ((A 1).map (· ^ m)).sum := by
    intro m hm
    obtain ⟨E, _, _, _, hdeg, hE⟩ := hLef m hm
    have h2 := hcount E
    rw [hdeg] at h2
    have hIic : (Finset.Iic (2 * 1) : Finset ℕ) = {0, 1, 2} := by decide
    rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hA0, hA2] at h2
    have h3 : (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        1 - ((A 1).map (· ^ m)).sum + (ℓ : ℂ) ^ m := by
      rw [h2]; push_cast; simp; ring
    rw [h3] at hE
    linear_combination hE
  have hle : ∀ z ∈ e, ‖z‖ ≤ Real.sqrt ℓ := by
    intro z hz
    have key := Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg
      (a := fun x : (A 1) => (x : ℂ)) (b := fun y : e => (y : ℂ)) hsq
      (fun x => (hA1 x (Multiset.coe_mem)).le) (by
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [← RHIntake.WeilKummer.sum_map_pow_eq, ← RHIntake.WeilKummer.sum_map_pow_eq, hps n hn, sub_self,
          Complex.zero_re])
      ⟨z, ⟨0, Multiset.count_pos.mpr hz⟩⟩
    simpa using key
  have hweil : ∀ α : ℂ, Module.End.HasEigenvalue Fr α → ‖α‖ = Real.sqrt ℓ := by
    intro α hα
    have hαe : α ∈ e := by
      rw [he, Polynomial.mem_roots (LinearMap.charpoly_monic Fr).ne_zero]
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly Fr α).1 hα
    have hα0 : α ≠ 0 := by
      rintro rfl
      obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
      have h1 : Fr v = 0 := by simpa using hv.apply_eq_smul
      have h2 : (Ver * Fr) v = (ℓ : ℂ) • v := by rw [hVF]; simp [Nat.cast_smul_eq_nsmul]
      rw [Module.End.mul_apply, h1, map_zero] at h2
      have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
      exact hv.2 (smul_eq_zero.1 h2.symm |>.resolve_left this)
    have hinv : (ℓ : ℂ) / α ∈ e := by rw [← hdual]; exact Multiset.mem_map_of_mem _ hαe
    have hup := hle α hαe
    have hlo := hle _ hinv
    have hnα : 0 < ‖α‖ := norm_pos_iff.2 hα0
    rw [norm_div, Complex.norm_natCast] at hlo
    have hs : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have : Real.sqrt ℓ ≤ ‖α‖ := by
      rw [div_le_iff₀ hnα] at hlo
      nlinarith [Real.sqrt_nonneg (ℓ : ℝ)]
    exact le_antisymm hup this
  let D : RH.EsTower.ESWeilDatum ℓ :=
    { V := V, Fr := Fr, Ver := Ver, Fr_Ver := hFV, Ver_Fr := hVF, T := Fr + Ver, T_eq := rfl, weil := hweil }
  exact RH.EsTower.ESWeilDatum.hecke_eigenvalue_bound D hℓ

section Doors

open Matrix RH.EsTower AlgebraicCurve ModularCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The point-count door, unconditional.** `EichlerCorrespondence m B primes` holds if, for every `ℓ ∈ primes`, there
are a finite field `F` with `ℓ` elements, a smooth projective geometrically irreducible curve `X` over `Spec F` and
complex `α j, β j` with `#X(E) = 1 + ℓⁿ − ∑_j (α jⁿ + β jⁿ)` over an extension of each degree `n ≥ 1`, every eigenvalue
`λ` of `B ℓ` on a nonzero real `v` with `m ⬝ᵥ v = 0` being some `α j + β j`. -/
theorem eichlerCorrespondence_of_pointCount_curve {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (hPC : ∀ ℓ ∈ primes, ∃ (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = ℓ)
      (X : Over (Spec (.of F))) (_ : GeometricallyIrreducible X.hom) (_ : WeilConjectures.IsProjectiveOver F X.hom)
      (_ : SmoothOfRelativeDimension 1 X.hom) (κ : Type) (_ : Fintype κ) (α β : κ → ℂ),
      (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
        Module.finrank F E = n ∧
        (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
          1 + (ℓ : ℂ) ^ n - ∑ j, (α j ^ n + β j ^ n)) ∧
      ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v → ∃ j, (lam : ℂ) = α j + β j) :
    EichlerCorrespondence m B primes := by
  refine RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan fun ℓ hℓ v lam hv hperp hev => ?_
  obtain ⟨F, _, _, hF, X, _, hproj, _, κ, _, α, β, hLef, hcover⟩ := hPC ℓ hℓ
  obtain ⟨j, hj⟩ := hcover v lam hv hperp hev
  have h := (ramanujan_of_pointCount_curve F hF X hproj α β hLef j).2.2
  rw [← hj] at h
  simpa [Complex.norm_real, Real.norm_eq_abs] using h

/-- **The Tate–Lefschetz door, unconditional.** As `RH.EsTower.Wire.eichlerCorrespondence_of_tate_lefschetz` with the
Weil conjectures for the projective curve `X` from the tree in place of the hypothesis `hW`. -/
theorem eichlerCorrespondence_of_tate_lefschetz_curve {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : ∀ ℓ ∈ primes,
      ∃ (K : Type) (_ : Field K) (N : ℕ) (_ : NeZero N) (_ : IsAlgClosed K)
        (_ : IsCurveOver K (modularFunctionFieldC K N)) (_ : Fact ℓ.Prime) (_ : CharP K ℓ)
        (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)
        (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V)
        (φ : (ι → ℂ) →ₗ[ℂ] V) (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = ℓ)
        (X : Over (Spec (.of F))) (_ : GeometricallyIrreducible X.hom) (_ : WeilConjectures.IsProjectiveOver F X.hom)
        (_ : SmoothOfRelativeDimension 1 X.hom),
        (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
          Module.finrank F E = n ∧
          (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
            1 + (ℓ : ℂ) ^ n -
              (((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (· ^ n)).sum) ∧
        ((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (fun z => (ℓ : ℂ) / z) =
          (LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots ∧
        (∀ v : ι → ℝ, m ⬝ᵥ v = 0 → φ (fun i => (v i : ℂ)) = 0 → v = 0) ∧
        (∀ w : ι → ℂ, φ ((B ℓ).map (Complex.ofRealHom) *ᵥ w) = ρ (RHIntake.FLTLink.TE K N data hKr) (φ w))) :
    EichlerCorrespondence m B primes := by
  refine RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan fun ℓ hℓ v lam hv hperp hev => ?_
  obtain ⟨K, _, N, _, _, _, hp, _, data, hKr, V, _, _, _, ρ, φ, F, _, _, hF, X, _, hproj, _, hLef, hdual, hinj,
    hint⟩ := h ℓ hℓ
  have hsurj := RHIntake.FrSurj.frE_surjective K N data hKr
  have hFV : ρ (RHIntake.FLTLink.FrE K N data hKr) * ρ (RHIntake.FLTLink.VerE K N data hKr) =
      (ℓ : Module.End ℂ V) := by
    rw [← map_mul, RHIntake.FLTLink.fr_mul_ver K N data hKr hsurj]; exact map_natCast ρ ℓ
  have hVF : ρ (RHIntake.FLTLink.VerE K N data hKr) * ρ (RHIntake.FLTLink.FrE K N data hKr) =
      (ℓ : Module.End ℂ V) := by
    rw [← map_mul, RHIntake.FLTLink.ver_mul_fr K N data hKr]; exact map_natCast ρ ℓ
  have hR := ramanujan_of_weil_kummer_curve hp.out.pos F hF X hproj V
    (ρ (RHIntake.FLTLink.FrE K N data hKr)) (ρ (RHIntake.FLTLink.VerE K N data hKr)) hFV hVF hLef hdual
  set w : ι → ℂ := fun i => (v i : ℂ) with hw
  have hBw : (B ℓ).map Complex.ofRealHom *ᵥ w = (lam : ℂ) • w := by
    funext i
    have := congrFun hev i
    have h2 := RingHom.map_mulVec Complex.ofRealHom (B ℓ) v i
    rw [this] at h2
    change ((B ℓ).map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ v)) i = _
    rw [← h2]
    simp [hw]
  have hφ0 : φ w ≠ 0 := fun h0 => hv (hinj v hperp h0)
  have hT : Module.End.HasEigenvalue
      (ρ (RHIntake.FLTLink.FrE K N data hKr) + ρ (RHIntake.FLTLink.VerE K N data hKr)) (lam : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := φ w)
    refine ⟨?_, hφ0⟩
    rw [Module.End.mem_eigenspace_iff, ← map_add, ← RHIntake.FLTLink.T_eq_add K N data hKr, ← hint, hBw, map_smul]
  have := (hR _ hT).2
  simpa using this

end Doors

end RH.WeilCurves
