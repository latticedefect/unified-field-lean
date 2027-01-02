import Vendor.Whole.Jan02.KummerSheaf.Sheaf
import Vendor.Whole.Jan01.TwinEveryDegree.AffinePoints
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RationalPointsDegreeOne

/-!
# II.2: the character sum is the alternating trace of Frobenius on `Hⁱ_c(ℒ_c)`

Tom, 2027-01-02: "Finish (II) first".

For `A` a `k`-algebra over a finite field `k`, with `Spec A` connected, Noetherian, separated of finite type and compactified, `2` and
`c` units in `A` and `2 ≠ char k`:

  `Σ_{σ : A →ₐ[k] k} η(σ c) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(Spec A_k̄, ℒ_c))`   (**`sum_quadraticChar_eq_alternating_trace`**),

`η` the quadratic character of `k`. This is the port's trace formula (`LAdicSheaf.traceFormula`, Stacks 03V2) for the Kummer sheaf: the
sum over closed points of degree one is the sum over the `k`-points (`finsum_residueDegree_eq_one_eq_sum`), which are the `k`-algebra
maps `A → k` (`rationalPointsAlgEquiv`), and at such a point the stalk trace is the quadratic character of `σ c`
(`trace_kummerSheaf_rationalPoint`: the residue field is `k` through `τ : κ(x) ≅ k`, and `σ = τ ∘ (evaluation at x)`).

With `AffinePoints.awayPointsEquiv` and `Arrangement.shortSum_eq_arrangement`, at `A = k[x₁,…,x_t][1/g]` the left side is Lemma 3's short
sum: the first clause of `ArrangementCohomology`, as a trace formula.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace RH.KummerSheaf

attribute [local instance] HasDerivedCategory.standard Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

variable (k A) in
/-- The structure map `Spec A → Spec k`. -/
abbrev structMap : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))

/-- **The `k`-points of `Spec A` are the `k`-algebra maps `A → k`.** -/
def rationalPointsAlgEquiv : rationalPoints (structMap k A) ≃ (A →ₐ[k] k) :=
  (rationalPointsEquivFieldValuedPoints _).trans (RH.TwinEveryDegree.AffinePoints.specPointsEquiv A k)

/-- At a rational point `y` hitting `x` with `τ : κ(x) → k`, the point's algebra map is `τ ∘ (evaluation at x)`. -/
theorem rationalPointsAlgEquiv_apply (y : rationalPoints (structMap k A)) (a : A) :
    rationalPointsAlgEquiv y a =
      ((Scheme.SpecToEquivOfField k (Spec (.of A)) y.1).2).hom
        (Stacks.ArtinSchreier.residueRingHom A (Scheme.SpecToEquivOfField k (Spec (.of A)) y.1).1 a) := by
  have hy := (Scheme.SpecToEquivOfField k (Spec (.of A))).symm_apply_apply y.1
  have key : Spec.preimage y.1 = Spec.preimage ((Spec (.of A)).fromSpecResidueField
      (Scheme.SpecToEquivOfField k (Spec (.of A)) y.1).1) ≫ (Scheme.SpecToEquivOfField k (Spec (.of A)) y.1).2 := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
    conv_lhs => rw [← hy]
    rfl
  show (Spec.preimage y.1).hom a = _
  rw [key]
  rfl

variable [Fintype k] [DecidableEq k] [LocallyOfFiniteType (structMap k A)]

omit [Algebra k A] [Fintype k] [DecidableEq k] [LocallyOfFiniteType (structMap k A)] in
/-- Squares are carried both ways by a surjective map of fields. -/
theorem isSquare_iff_of_surjective {K L : Type*} [Field K] [Field L] (τ : K →+* L) (hs : Function.Surjective τ) (a : K) :
    IsSquare a ↔ IsSquare (τ a) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨τ r, by rw [hr, map_mul]⟩
  · rintro ⟨s, hs'⟩
    obtain ⟨r, rfl⟩ := hs s
    exact ⟨r, τ.injective (by rw [map_mul, ← hs'])⟩

/-- **At a rational point, `c(x)` is a square in `κ(x)` exactly when `σ c` is a square in `k`**: `τ : κ(x) → k` is a bijection,
`κ(x)` having `#k` elements. -/
theorem isSquare_residue_iff (y : rationalPoints (structMap k A)) (a : A) :
    IsSquare (Stacks.ArtinSchreier.residueRingHom A (rationalPointsEquivDegreeOne (structMap k A) y).1.1 a) ↔
      IsSquare (rationalPointsAlgEquiv y a) := by
  rw [rationalPointsAlgEquiv_apply, rationalPointsEquivDegreeOne_apply]
  have hdeg := (rationalPointsEquivDegreeOne (structMap k A) y).2
  rw [rationalPointsEquivDegreeOne_apply] at hdeg
  have hcard := natCard_residueField_of_residueDegree_eq_one (structMap k A) _ hdeg
  refine isSquare_iff_of_surjective ((Scheme.SpecToEquivOfField k (Spec (.of A)) y.1).2.hom) ?_ _
  have hinj := ((Scheme.SpecToEquivOfField k (Spec (.of A)) y.1).2.hom).injective
  have : Finite ((Spec (.of A)).residueField (Scheme.SpecToEquivOfField k (Spec (.of A)) y.1).1) :=
    Finite.of_injective _ hinj
  exact (hinj.bijective_of_nat_card_le (by rw [hcard, Nat.card_eq_fintype_card])).2

variable {c : A} (hc : IsUnit c) (h2 : IsUnit (2 : A))

include hc in
theorem kummerValue_rationalPoint (y : rationalPoints (structMap k A)) :
    ((-1 : ℚ_[2]) ^ (kummerValue c (rationalPointsEquivDegreeOne (structMap k A) y).1.1).val) =
      ((quadraticChar k (rationalPointsAlgEquiv y c) : ℤ) : ℚ_[2]) := by
  classical
  have hσ : rationalPointsAlgEquiv y c ≠ 0 := (hc.map (rationalPointsAlgEquiv y)).ne_zero
  rw [kummerValue]
  by_cases h : IsSquare (rationalPointsAlgEquiv y c)
  · rw [if_pos ((isSquare_residue_iff y c).2 h), (quadraticChar_one_iff_isSquare hσ).2 h]
    simp
  · rw [if_neg (fun h' => h ((isSquare_residue_iff y c).1 h')), quadraticChar_neg_one_iff_not_isSquare.2 h]
    show (-1 : ℚ_[2]) ^ (1 : ℕ) = ((-1 : ℤ) : ℚ_[2])
    push_cast
    exact pow_one _

variable [ConnectedSpace (Spec (.of A))]
  (B : BigEtaleSite.{u}) (hX : schemeSizeBelow B.cutoff (Spec (.of A)))
  [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (2 ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (2 ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B (Stacks.ArtinSchreier.specObject A B hX).1
    (Stacks.ArtinSchreier.specObject A B hX).2) (ModuleCat.{u + 1} (ZMod (2 ^ (n + 1))))]
  [IsNoetherian (Spec (.of A))]

/-- **The stalk trace of `ℒ_c` at a rational point is the quadratic character of `σ c`.** -/
theorem trace_kummerSheaf_rationalPoint (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (cover hc h2)) (y : rationalPoints (structMap k A)) :
    LinearMap.trace ℚ_[2] _
        (LAdicSheaf.rationalStalkFrobenius B (Stacks.ArtinSchreier.specObject A B hX) 2 (kummerSheaf hc h2 B hX x p₀)
          (rationalPointsEquivDegreeOne (structMap k A) y).1.1
          (finite_residueField (structMap k A) _ (rationalPointsEquivDegreeOne (structMap k A) y).1.2)) =
      ((quadraticChar k (rationalPointsAlgEquiv y c) : ℤ) : ℚ_[2]) := by
  rw [trace_stalkFrobenius_kummerSheaf hc h2 B hX (structMap k A) x p₀ (rationalPointsEquivDegreeOne (structMap k A) y).1,
    kummerValue_rationalPoint hc y]

variable [QuasiCompact (structMap k A)] [IsSeparated (structMap k A)]
  (j : CompactificationOf (Over.mk (structMap k A))) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **II.2: `Σ_{σ : A → k} η(σ c) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(Spec A_k̄, ℒ_c))`**, the trace formula for the quadratic Kummer sheaf. -/
theorem sum_quadraticChar_eq_alternating_trace [Fintype (A →ₐ[k] k)] (hp : 2 ≠ p) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (cover hc h2)) :
    (∑ σ : A →ₐ[k] k, ((quadraticChar k (σ c) : ℤ) : ℚ_[2])) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[2]) else -1) *
        LinearMap.trace ℚ_[2]
          (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (Stacks.ArtinSchreier.specObject A B hX) 2
            (structMap k A) j kbar (kummerSheaf hc h2 B hX x p₀) i)
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B (Stacks.ArtinSchreier.specObject A B hX) 2
            (structMap k A) j kbar p q hcard (kummerSheaf hc h2 B hX x p₀) i).hom := by
  classical
  obtain ⟨-, -, h⟩ := LAdicSheaf.traceFormula B (Stacks.ArtinSchreier.specObject A B hX) 2 (structMap k A) j kbar p q
    hcard hp (kummerSheaf hc h2 B hX x p₀)
  rw [← h]
  have : Finite (rationalPoints (structMap k A)) := finite_rationalPoints (structMap k A)
  let : Fintype (rationalPoints (structMap k A)) := Fintype.ofFinite _
  rw [finsum_residueDegree_eq_one_eq_sum (structMap k A)]
  rw [Finset.sum_congr rfl fun y _ => trace_kummerSheaf_rationalPoint hc h2 B hX x p₀ y]
  exact (Fintype.sum_equiv rationalPointsAlgEquiv _ _ fun y => rfl).symm

end RH.KummerSheaf

end

#print axioms RH.KummerSheaf.sum_quadraticChar_eq_alternating_trace
