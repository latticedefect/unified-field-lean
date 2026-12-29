import Vendor.Whole.Dec29.WeilFamily.FrobeniusTrace

/-!
# The port's `H¹` Frobenius of every fibre `E_y` has trace `a_{E_y}` and determinant `#κ(y)`

Tom, 2026-12-29: "build the universal curve for tau too".

`FrobeniusTrace.lean` reduced `MonodromyFrobeniusTrace` to `StalkFrobeniusTraceR1`: the `ℤ/ℓⁿ⁺¹`-trace of the
geometric Frobenius on the stalk of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ` is `a_{E_y}`. That statement holds two things: that the stalk
at `ȳ` with its Frobenius is `H¹` of the fibre `E_y` with the Frobenius of `κ(y)` (proper base change, Frobenius
equivariant), and that the Frobenius of `κ(y)` on `H¹(E_{ȳ}, ℚ_ℓ)` has trace `a_{E_y}` (the Lefschetz count with
`H⁰ = 1`, `H² = q`). The second is proved here, with the determinant:

* **`weilMultisets_rationalFrobenius`**: for `X` smooth proper geometrically irreducible over a finite field and any
  `ι : ℚ̄_ℓ → ℂ`, the multisets `ι(roots of det(t − F_j | Hʲ(X_k̄, ℚ_ℓ)))` of the port's Frobenius are Weil multisets
  (the construction inside AxiomMath's `weil_conjectures`, for a given `ℓ` and `ι`);
* **`trace_det_rationalFrobenius_one_of_model`**: for a model `V` of an elliptic curve `W`, `Tr(F₁ | H¹(V_k̄, ℚ_ℓ)) = a_W`
  and `det(F₁) = q` (`RH.WeilHodge.weil_H1_eq_curveRoots`: `A 1 = {π, π̄}`, the roots of `x² − a x + q`);
* **`fibreFrobenius_trace`, `fibreFrobenius_det`**: for every closed point `y` of `U_{𝔽_p}` (`2 ≠ 0` in `𝔽_p`) and
  `ℓ ≠ p`, the port's Frobenius on `H¹` of the fibre `E_y = EFibre (ZMod p) κ(y) φ_y` has trace
  `a_{E_y} = (curveAtPoint y).traceOfFrobenius` and determinant `#κ(y)` (geometric irreducibility `univFibreGeomIrred`,
  smoothness `smooth_fibre`, the count `univFibreCount`);
* **`StalkFibreH1`** (named, the remaining link): at every closed point the level traces of the stalk Frobenius of
  `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ` are the reductions mod `ℓⁿ⁺¹` of one `t ∈ ℤ_ℓ` equal to the port's trace on `H¹(E_y, ℚ_ℓ)`;
  `StalkFibreH1Det` the same for determinants. **`stalkFrobeniusTraceR1_of_stalkFibreH1`** and
  **`monodromyFrobeniusTrace_of_stalkFibreH1`**: that link gives `MonodromyFrobeniusTrace` (and `det σ(F_y) = #κ(y)`).

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LeanEval.AlgebraicGeometry.WeilConjectures Stacks.EtaleCohomology

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

/-! ## The port's Frobenius charpoly roots are Weil multisets -/

section Model

variable {k : Type} [Field k] [Fintype k]

/-- **The Weil multisets of the port's Frobenius**: for `X` smooth proper geometrically irreducible of dimension `d`
over the finite field `k`, a prime `ℓ ≠ char k` and an embedding `ι : ℚ̄_ℓ → ℂ`, the multisets `A_j` of the images under
`ι` of the roots of `det(t − F_j | Hʲ(X_k̄, ℚ_ℓ))` are a system of Weil multisets. This is the construction inside
AxiomMath's `weil_conjectures`, with `ℓ` and `ι` given. -/
theorem weilMultisets_rationalFrobenius (X : Over (Spec (.of k))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ℓ ≠ ringChar k)]
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) :
    RH.WeilDischarge.WeilMultisets k X d (fun j =>
      (((Weil.rationalFrobenius (BigEtaleSite.containing X.left)
        ⟨X.left, BigEtaleSite.contains_containing X.left⟩ X.hom ℓ j).charpoly).map
          (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))).roots.map ι) := by
  classical
  let f : X.left ⟶ Spec (.of k) := X.hom
  have : IsProper f := ‹IsProper X.hom›
  have : SmoothOfRelativeDimension d f := ‹SmoothOfRelativeDimension d X.hom›
  have : GeometricallyIrreducible f := ‹GeometricallyIrreducible X.hom›
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  let B := AlgebraicGeometry.BigEtaleSite.containing X.left
  let S : B.Scheme := ⟨X.left, AlgebraicGeometry.BigEtaleSite.contains_containing X.left⟩
  choose P hP using Weil.exists_map_int_eq_rationalFrobeniusCharpolyReverse B S (f := f) ℓ
  have hW := Weil.isWeilZetaFactorization_of_map_int B S f ℓ d P hP
  let L := AlgebraicClosure ℚ_[ℓ]
  set χ : ℕ → ℚ_[ℓ][X] := fun j => (Weil.rationalFrobenius B S f ℓ j).charpoly with hχ
  have hχ0 : ∀ j, (χ j).coeff 0 ≠ 0 := fun j =>
    Weil.coeff_zero_charpoly_rationalFrobenius_ne_zero B S f ℓ j
  have hχm : ∀ j, (χ j).Monic := fun j => LinearMap.charpoly_monic _
  have hinjℓ : Function.Injective (Int.castRingHom ℚ_[ℓ]) := RingHom.injective_int _
  set Q : ℕ → ℤ[X] := fun j => (P j).reverse with hQdef
  have hQ : ∀ j, (Q j).map (Int.castRingHom ℚ_[ℓ]) = χ j := by
    intro j
    rw [hQdef, ← reverse_map_of_injective hinjℓ, hP j, Weil.rationalFrobeniusCharpolyReverse,
      reverse_reverse_of_coeff_zero_ne_zero (hχ0 j)]
  have hQm : ∀ j, (Q j).Monic := by
    intro j
    have h := (hχm j).leadingCoeff
    rw [← hQ j, leadingCoeff_map_of_injective hinjℓ] at h
    exact Int.cast_injective (α := ℚ_[ℓ]) (by simpa using h)
  set A : ℕ → Multiset ℂ := fun j => ((χ j).map (algebraMap ℚ_[ℓ] L)).roots.map ι with hA
  have hsplit : ∀ j, (χ j).map (algebraMap ℚ_[ℓ] L) =
      (((χ j).map (algebraMap ℚ_[ℓ] L)).roots.map fun a => Polynomial.X - C a).prod := fun j =>
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((hχm j).map _)
      IsAlgClosed.card_roots_eq_natDegree).symm
  have hQC : ∀ j, (Q j).map (Int.castRingHom ℂ) = ((A j).map fun a => Polynomial.X - C a).prod := by
    intro j
    have : Int.castRingHom ℂ = (ι.comp (algebraMap ℚ_[ℓ] L)).comp (Int.castRingHom ℚ_[ℓ]) :=
      RingHom.ext_int _ _
    rw [this, ← Polynomial.map_map, ← Polynomial.map_map, hQ j, hsplit j,
      Polynomial.map_multiset_prod, Multiset.map_map, hA, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hAroots : ∀ j, A j = ((Q j).map (Int.castRingHom ℂ)).roots := fun j => by
    rw [hQC j, roots_multiset_prod_X_sub_C]
  have hPC : ∀ j ≤ 2 * d, (P j).map (Int.castRingHom ℂ) =
      ((A j).map fun a => 1 - C a * Polynomial.X).prod := by
    intro j hj
    have hP0 : (P j).coeff 0 ≠ 0 := by rw [hW.1 j hj]; exact one_ne_zero
    rw [← reverse_reverse_of_coeff_zero_ne_zero hP0,
      ← reverse_map_of_injective (RingHom.injective_int _)]
    change ((Q j).map (Int.castRingHom ℂ)).reverse = _
    rw [hQC j, reverse_multiset_prod_X_sub_C]
  refine ⟨?_, fun i hi => ⟨?_, fun φ => ?_, fun α hα => ⟨?_, ?_⟩⟩, fun E _ _ _ => ?_⟩
  · -- `A_0 = {1}`
    have hQ0 : Q 0 = Polynomial.X - C 1 := by
      rw [hQdef]
      simp only
      rw [hW.2.1, sub_eq_neg_add, ← C_1, reverse_add_C, reverse_neg, natDegree_neg, natDegree_X,
        pow_one]
      have hX : (Polynomial.X : ℤ[X]).reverse = 1 := by
        rw [← one_mul Polynomial.X, reverse_mul_X]
        simpa using reverse_C (1 : ℤ)
      rw [hX]
      simp
      ring
    show A 0 = {1}
    rw [hAroots 0, hQ0]
    simpa using roots_X_sub_C (1 : ℂ)
  · -- duality
    have hdual := Weil.isCharpolyDual_rationalFrobenius B S f ℓ d hi
    unfold Weil.Polynomial.IsCharpolyDual at hdual
    show A (2 * d - i) = (A i).map _
    rw [hA]
    simp only
    rw [show (Weil.rationalFrobenius B S f ℓ (2 * d - i)).charpoly = χ (2 * d - i) from rfl,
      show (Weil.rationalFrobenius B S f ℓ i).charpoly = χ i from rfl] at hdual
    have h := roots_multiset_prod_X_sub_C (((χ i).map (algebraMap ℚ_[ℓ] L)).roots.map
      fun μ => algebraMap ℚ_[ℓ] L ((Fintype.card k : ℚ_[ℓ]) ^ d) / μ)
    rw [Multiset.map_map, Function.comp_def] at h
    rw [hdual, h, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [Nat.card_eq_fintype_card]
  · -- stability under automorphisms of `ℂ`
    have h := roots_map_of_injective_of_card_eq_natDegree (f := (φ : ℂ →+* ℂ)) φ.injective
      (IsAlgClosed.card_roots_eq_natDegree (p := (Q i).map (Int.castRingHom ℂ)))
    rw [RingEquiv.coe_toRingHom] at h
    show (A i).map φ = A i
    rw [hAroots i, h, Polynomial.map_map]
    congr 2
    exact RingHom.ext_int _ _
  · -- integrality
    change α ∈ A i at hα
    rw [hAroots i] at hα
    refine ⟨Q i, hQm i, ?_⟩
    have h := (mem_roots ((hQm i).map _).ne_zero).1 hα
    rwa [IsRoot, Polynomial.eval_map, ← algebraMap_int_eq] at h
  · -- the absolute values (Deligne)
    change α ∈ A i at hα
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hα
    have hμ' : aeval μ (χ i) = 0 := by
      have h := (mem_roots ((hχm i).map _).ne_zero).1 hμ
      rwa [IsRoot, Polynomial.eval_map, ← aeval_def] at h
    have h := (Weil.satisfiesWeilEstimate B S f (ℓ := ℓ) i μ hμ').2
      (ι.comp (IntermediateField.adjoin ℚ {μ}).val.toRingHom)
    rw [RingHom.comp_apply] at h
    have hval : (IntermediateField.adjoin ℚ {μ}).val (IntermediateField.AdjoinSimple.gen ℚ μ) =
      μ := rfl
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hval] at h
    rw [h, Nat.card_eq_fintype_card, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  · -- the point counts
    have hm : Module.finrank k E ≠ 0 := Module.finrank_pos.ne'
    have : NeZero (Module.finrank k E) := ⟨hm⟩
    rw [Nat.card_congr (overHomEquivFieldValuedPoints X E)]
    have h1 : Nat.card (Stacks.EtaleCohomology.fieldValuedPoints X.hom E) =
        pointCountOfDegree f (Module.finrank k E) :=
      (pointCountOfDegree_eq_pointCount f E rfl).symm
    rw [h1, pointCountOfDegree_eq_sum_of_zetaSeries_mul_eq f (2 * d) P A hPC hW.2.2.2.2]
    congr 1
    ext j
    simp only [Finset.mem_range, Finset.mem_Iic]
    omega

/-- An embedding `ℚ̄_ℓ → ℂ` (both have the cardinality of the continuum), as in `weil_conjectures`. -/
theorem exists_algebraicClosure_padic_embedding (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (AlgebraicClosure ℚ_[ℓ] →+* ℂ) := by
  let L := AlgebraicClosure ℚ_[ℓ]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] L).injective
  have hLc : Cardinal.mk L ≤ Cardinal.continuum := by
    have : Algebra.IsAlgebraic ℚ_[ℓ] L := IsAlgClosure.isAlgebraic
    have h := Algebra.IsAlgebraic.lift_cardinalMk_le_max ℚ_[ℓ] L
    rw [← Cardinal.lift_le_continuum.{0, 0}]
    refine h.trans (max_le ?_ Cardinal.aleph0_le_continuum)
    exact Cardinal.lift_le_continuum.2 (Padic.cardinalMk_le_continuum ℓ)
  obtain ⟨ι, -⟩ := RingHom.exists_comp_algebraMap_eq_of_countable (K := ℚ) hLc (algebraMap ℚ ℂ)
  exact ⟨ι⟩

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **The port's Frobenius on `H¹` of a model of an elliptic curve has trace `a_W` and determinant `q`.** For `V` smooth
proper geometrically irreducible of dimension one over `k` with the point counts of the elliptic curve `W` over every
finite extension, and `ℓ ≠ char k`: `Tr(F₁ | H¹(V_k̄, ℚ_ℓ)) = a_W = q + 1 − #W(k)` and `det(F₁) = q = #k`. The charpoly
roots of `F₁`, sent to `ℂ`, are a Weil multiset (`weilMultisets_rationalFrobenius`), hence `{π, π̄}`, the roots of
`x² − a_W x + q` (`RH.WeilHodge.weil_H1_eq_curveRoots`). -/
theorem trace_det_rationalFrobenius_one_of_model (W : WeierstrassCurve k) [W.IsElliptic] (V : Over (Spec (.of k)))
    [GeometricallyIrreducible V.hom] [IsProper V.hom] [SmoothOfRelativeDimension 1 V.hom]
    (hV : RH.WeilHodge.IsWeierstrassModel p W V) (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ℓ ≠ ringChar k)] :
    LinearMap.trace ℚ_[ℓ] _ (Weil.rationalFrobenius (BigEtaleSite.containing V.left)
        ⟨V.left, BigEtaleSite.contains_containing V.left⟩ V.hom ℓ 1) = (W.traceOfFrobenius : ℚ_[ℓ]) ∧
      LinearMap.det (Weil.rationalFrobenius (BigEtaleSite.containing V.left)
        ⟨V.left, BigEtaleSite.contains_containing V.left⟩ V.hom ℓ 1) = (Nat.card k : ℚ_[ℓ]) := by
  obtain ⟨ι⟩ := exists_algebraicClosure_padic_embedding ℓ
  let L := AlgebraicClosure ℚ_[ℓ]
  set F := Weil.rationalFrobenius (BigEtaleSite.containing V.left)
    ⟨V.left, BigEtaleSite.contains_containing V.left⟩ V.hom ℓ 1 with hF
  have hA := weilMultisets_rationalFrobenius V 1 ℓ ι
  have h1 := (RH.WeilHodge.weil_H1_eq_curveRoots W V hV).2 _ hA
  -- `h1 : roots of charpoly F (in ℚ̄_ℓ), sent to ℂ, = {π, π̄}`
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots W.traceOfFrobenius (Nat.card k)
  rw [RH.WeilHodge.curveRoots, RH.WeilHodge.frobRoots_eq hs hm] at h1
  let b := Module.finBasis ℚ_[ℓ] (Weil.rationalCohomology (BigEtaleSite.containing V.left)
    ⟨V.left, BigEtaleSite.contains_containing V.left⟩ V.hom ℓ 1)
  set M := LinearMap.toMatrix b b F with hM
  have hcp : (M.map (algebraMap ℚ_[ℓ] L)).charpoly = F.charpoly.map (algebraMap ℚ_[ℓ] L) := by
    rw [Matrix.charpoly_map, hM, LinearMap.charpoly_toMatrix]
  have hinj : Function.Injective (ι.comp (algebraMap ℚ_[ℓ] L)) := (ι.comp (algebraMap ℚ_[ℓ] L)).injective
  refine ⟨hinj ?_, hinj ?_⟩
  · have ht : algebraMap ℚ_[ℓ] L (LinearMap.trace ℚ_[ℓ] _ F) =
        (F.charpoly.map (algebraMap ℚ_[ℓ] L)).roots.sum := by
      rw [LinearMap.trace_eq_matrix_trace ℚ_[ℓ] b, ← hM, AddMonoidHom.map_trace,
        Matrix.trace_eq_sum_roots_charpoly, hcp]
    rw [RingHom.comp_apply, ht, RingHom.comp_apply, map_intCast, map_multiset_sum]
    rw [show (F.charpoly.map (algebraMap ℚ_[ℓ] L)).roots.map ι = {α, β} from h1]
    rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, hs, map_intCast]
  · have hd : algebraMap ℚ_[ℓ] L (LinearMap.det F) = (F.charpoly.map (algebraMap ℚ_[ℓ] L)).roots.prod := by
      rw [← LinearMap.det_toMatrix b, ← hM, RingHom.map_det, RingHom.mapMatrix_apply,
        Matrix.det_eq_prod_roots_charpoly, hcp]
    rw [RingHom.comp_apply, hd, RingHom.comp_apply, map_natCast, map_multiset_prod]
    rw [show (F.charpoly.map (algebraMap ℚ_[ℓ] L)).roots.map ι = {α, β} from h1]
    rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, hm, Int.cast_natCast, map_natCast]

end Model

/-! ## The fibre `E_y` over a closed point of `U_{𝔽_p}` -/

section Fibre

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- `κ(y)` as a `ZMod p`-algebra, through evaluation `k[A, B][1/Δ] → κ(y)`. -/
abbrev residueAlgebra (y : closedPoints (UBase (ZMod p))) :
    Algebra (ZMod p) ((UBase (ZMod p)).residueField y.1) :=
  ((evalAt (ZMod p) y.1).comp (algebraMap (ZMod p) (Coord (ZMod p)))).toAlgebra

attribute [local instance] residueAlgebra

/-- Evaluation at `y` as a `ZMod p`-algebra map: the point `φ_y` of `U` with values in `κ(y)`. -/
def evalAlgHom (y : closedPoints (UBase (ZMod p))) :
    Coord (ZMod p) →ₐ[ZMod p] (UBase (ZMod p)).residueField y.1 :=
  { evalAt (ZMod p) y.1 with commutes' := fun _ => rfl }

/-- The Weierstrass curve of the fibre at `φ_y` is `curveAtPoint y`. -/
theorem fibre_evalAlgHom (y : closedPoints (UBase (ZMod p))) :
    fibre (ZMod p) _ (evalAlgHom p y) = curveAtPoint (ZMod p) y.1 := rfl

/-- The finite residue field `κ(y)`, as a `Fintype`. -/
abbrev fintypeResidue (y : closedPoints (UBase (ZMod p))) : Fintype ((UBase (ZMod p)).residueField y.1) :=
  have := finite_residueField_U p y
  Fintype.ofFinite _

/-- `κ(y)` has characteristic `p`. -/
theorem charP_residue (y : closedPoints (UBase (ZMod p))) : CharP ((UBase (ZMod p)).residueField y.1) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p

/-- **The fibre `E_y = E ×_U Spec κ(y)`** over the closed point `y`, as a scheme over `κ(y)`. -/
abbrev fibreE (y : closedPoints (UBase (ZMod p))) : Over (Spec (.of ((UBase (ZMod p)).residueField y.1))) :=
  EFibre (ZMod p) _ (evalAlgHom p y)

/-- `E_y → Spec κ(y)` is proper. -/
instance isProper_fibreE (y : closedPoints (UBase (ZMod p))) : IsProper (fibreE p y).hom :=
  isProper_fibre (ZMod p) _ (evalAlgHom p y)

/-- **The port's Frobenius on `H¹(E_{y, κ(y)^alg}, ℚ_ℓ)`**: `Weil.rationalFrobenius` of the fibre `E_y` over `κ(y)`. -/
def fibreFrobenius (y : closedPoints (UBase (ZMod p))) :
    Module.End ℚ_[ℓ] (Weil.rationalCohomology (BigEtaleSite.containing (fibreE p y).left)
      ⟨(fibreE p y).left, BigEtaleSite.contains_containing _⟩ (fibreE p y).hom ℓ 1) :=
  letI := fintypeResidue p y
  Weil.rationalFrobenius (BigEtaleSite.containing (fibreE p y).left)
    ⟨(fibreE p y).left, BigEtaleSite.contains_containing _⟩ (fibreE p y).hom ℓ 1

/-- **The port's Frobenius on `H¹` of the fibre `E_y` has trace `a_{E_y}` and determinant `#κ(y)`**, for every closed
point `y` of `U_{𝔽_p}`, `2 ≠ 0` in `𝔽_p` and `ℓ ≠ p`. -/
theorem fibreFrobenius_trace_det (hℓp : ℓ ≠ p) (h2 : (2 : ZMod p) ≠ 0) (y : closedPoints (UBase (ZMod p))) :
    LinearMap.trace ℚ_[ℓ] _ (fibreFrobenius p ℓ y) = ((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ℚ_[ℓ]) ∧
      LinearMap.det (fibreFrobenius p ℓ y) = (Nat.card ((UBase (ZMod p)).residueField y.1) : ℚ_[ℓ]) := by
  letI := fintypeResidue p y
  haveI := charP_residue p y
  haveI : Fact (ℓ ≠ ringChar ((UBase (ZMod p)).residueField y.1)) :=
    ⟨by rw [ringChar.eq ((UBase (ZMod p)).residueField y.1) p]; exact hℓp⟩
  have h2' : (2 : (UBase (ZMod p)).residueField y.1) ≠ 0 := by
    have : (2 : (UBase (ZMod p)).residueField y.1) = algebraMap (ZMod p) _ 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) _).injective).2 h2
  haveI := fibre_isElliptic (ZMod p) _ h2' (evalAlgHom p y)
  haveI : GeometricallyIrreducible (fibreE p y).hom := univFibreGeomIrred (ZMod p) _ (evalAlgHom p y)
  haveI := smooth_fibre (ZMod p) (univSmooth_of_two_ne_zero (ZMod p) h2) _ (evalAlgHom p y)
  have hV : RH.WeilHodge.IsWeierstrassModel p (fibre (ZMod p) _ (evalAlgHom p y)) (fibreE p y) := fun m _ => by
    rw [Nat.card_congr (fibrePointsEquiv (ZMod p) _ (FiniteField.Extension _ p m) (evalAlgHom p y)),
      univFibreCount (ZMod p) h2, fibre_baseChange]
  exact trace_det_rationalFrobenius_one_of_model (fibre (ZMod p) _ (evalAlgHom p y)) (fibreE p y) hV ℓ

/-! ## The remaining link: the stalk of `R¹toU_*` at `ȳ` is `H¹` of the fibre, with Frobenius -/

variable (h2 : (2 : ZMod p) ≠ 0) (hℓ : (ℓ : ZMod p) ≠ 0)

attribute [local instance] neZero_pow_succ

/-- **The stalk of `R¹toU_*` at `ȳ` is `H¹` of the fibre `E_y`, with its Frobenius** (named input, the remaining link):
at every closed point `y`, the `ℤ/ℓⁿ⁺¹`-traces of the geometric Frobenius on the stalks of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ` are
the reductions of one `t ∈ ℤ_ℓ`, and `t` is the trace of the port's Frobenius on `H¹(E_{y, κ(y)^alg}, ℚ_ℓ)`. This is
proper base change at `ȳ` (Tag 0DDF), compatible with the Frobenius of `κ(y)`, read level by level; it says nothing
about point counts. -/
def StalkFibreH1 : Prop :=
  ∀ y : closedPoints (UBase (ZMod p)), ∃ t : ℤ_[ℓ],
    (t : ℚ_[ℓ]) = LinearMap.trace ℚ_[ℓ] _ (fibreFrobenius p ℓ y) ∧
      ∀ n, zmodTrace (ℓ ^ (n + 1)) (r1StalkFrob p ℓ h2 hℓ y n) = PadicInt.toZModPow (n + 1) t

/-- The same link for determinants. -/
def StalkFibreH1Det : Prop :=
  ∀ y : closedPoints (UBase (ZMod p)), ∃ t : ℤ_[ℓ],
    (t : ℚ_[ℓ]) = LinearMap.det (fibreFrobenius p ℓ y) ∧
      ∀ n, zmodDet (ℓ ^ (n + 1)) (r1StalkFrob p ℓ h2 hℓ y n) = PadicInt.toZModPow (n + 1) t

/-- **The link gives the stalk statement**: with `fibreFrobenius_trace_det` (`Tr = a_{E_y}`), `StalkFibreH1` gives
`StalkFrobeniusTraceR1`. -/
theorem stalkFrobeniusTraceR1_of_stalkFibreH1 (hℓp : ℓ ≠ p) (h : StalkFibreH1 p ℓ h2 hℓ) :
    StalkFrobeniusTraceR1 p ℓ h2 hℓ := by
  intro y n
  obtain ⟨t, ht, hn⟩ := h y
  have hta : t = ((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ℤ_[ℓ]) := by
    apply Subtype.ext
    rw [ht, (fibreFrobenius_trace_det p ℓ hℓp h2 y).1, PadicInt.coe_intCast]
  rw [hn n, hta, map_intCast]

/-- **The link gives the stalk statement on determinants.** -/
theorem stalkFrobeniusDetR1_of_stalkFibreH1Det (hℓp : ℓ ≠ p) (h : StalkFibreH1Det p ℓ h2 hℓ) :
    StalkFrobeniusDetR1 p ℓ h2 hℓ := by
  intro y n
  obtain ⟨t, ht, hn⟩ := h y
  have hta : t = ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℤ_[ℓ]) := by
    apply Subtype.ext
    rw [ht, (fibreFrobenius_trace_det p ℓ hℓp h2 y).2, PadicInt.coe_intCast, Int.cast_natCast]
  rw [hn n, hta, map_intCast]

/-- **`MonodromyFrobeniusTrace` from the link**: for every `σ` lifting the level actions (as `exists_monodromy_rep_univ`
provides), `Tr σ(F_y) = a_{E_y}` at every closed point, given only that the stalk of `R¹toU_*` at `ȳ` is `H¹` of the
fibre with its Frobenius. -/
theorem monodromyFrobeniusTrace_of_stalkFibreH1 (hℓp : ℓ ≠ p) (h : StalkFibreH1 p ℓ h2 hℓ)
    (x : GeometricPoint (UBase (ZMod p)))
    (τ : LevelTrivialization ℓ (fun n => monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) 2)
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) (τ.basis n) g :
          Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j) :
    MonodromyFrobeniusTrace p ℓ x σ :=
  monodromyFrobeniusTrace_of_stalk p ℓ h2 hℓ (stalkFrobeniusTraceR1_of_stalkFibreH1 p ℓ h2 hℓ hℓp h) x τ σ hσ

/-- **`det σ(F_y) = #κ(y)` from the determinant link.** -/
theorem det_monodromy_frobenius_of_stalkFibreH1Det (hℓp : ℓ ≠ p) (h : StalkFibreH1Det p ℓ h2 hℓ)
    (x : GeometricPoint (UBase (ZMod p)))
    (τ : LevelTrivialization ℓ (fun n => monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) 2)
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) (τ.basis n) g :
          Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j)
    (y : closedPoints (UBase (ZMod p))) :
    (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
      ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]) :=
  det_monodromy_frobenius_of_stalk p ℓ h2 hℓ (stalkFrobeniusDetR1_of_stalkFibreH1Det p ℓ h2 hℓ hℓp h) x τ σ hσ y

end Fibre

end RH.WeilFamily
