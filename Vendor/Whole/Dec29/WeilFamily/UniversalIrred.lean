import Vendor.Whole.Dec29.WeilFamily.UniversalCount
import StacksFrontier.RingTheory.GeometricallyIntegral.HypersurfaceFibreIrreducibility0559
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# The fibres of the universal curve are geometrically irreducible

Tom, 2026-12-29: "build the universal curve for tau too".

`E = Proj (R[X, Y, Z]/(Y²Z − X³ − AXZ² − BZ³)) → U = Spec R`, `R = k[A, B][1/(4A³ + 27B²)]` (`UniversalScheme.lean`).
For a field `K` and a point `R → K`, the fibre `E ×_U Spec K` is covered by two charts (`iSup_basicOpen_YZ`):

* `exists_chart`: the chart over `D₊(T̄ᵢ)` is `Spec (S_{(T̄ᵢ)} ⊗_R K)`, the base change of `Proj.awayι` (Mathlib's
  `isPushout_tensorProduct`, `IsPullback.of_right'`), with image the preimage of `D₊(T̄ᵢ)` (`range_of_isPullback`);
* `chartTensorEquiv`: `S_{(T̄ᵢ)} ⊗_R K ≃ K[Y_j : j ≠ i]/(F|_{Tᵢ = 1})` (`chartQuotEquiv`, then the port's
  `MvPolynomial.quotientSpanTensorRingEquiv`);
* `isDomain_chartZ`: `K[x, y]/(y² − x³ − ax − b)` is a domain over every field: it embeds in the coordinate ring of
  `y² = x³ + ax + b` (`toCoord`, with left inverse `ofCoord`), a domain by Mathlib's
  `WeierstrassCurve.Affine.CoordinateRing` instance;
* `mk_X_yz_mul_eq_zero`: `z` is a non-zero-divisor of `K[x, z]/(z − x³ − axz² − bz³)` (`z` prime, `z ∤ f` since
  `f(1, 0) = −1`), so `D(z)` is dense in the chart `D₊(Ȳ)` (`dense_basicOpen`) and lies in `D₊(Z̄)`
  (`awayι_one_mem_Z_iff`);
* `irreducibleSpace_fibreK`: hence the closure of the irreducible image of the chart `D₊(Z̄)` is the whole fibre;
* **`geometricallyIrreducible_toU`**: `E → U` is geometrically irreducible, for every field `k`, no hypothesis;
* **`univFibreGeomIrred`**: `UnivFibreGeomIrred k` (`UniversalFibres.lean`) holds;
* **`towerSum_eq_sum_sym10_H1_univ_irred`**: for `p ≥ 5`, `n ≥ 1`, `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`
  over the fibres `E_φ` of the universal curve itself, with no hypothesis.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
  Stacks.AlgebraicGeometry.ProjPolyChart
open scoped TensorProduct

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ## The chart `Z = 1` over a field: `K[x, y]/(y² − x³ − a x − b)` is a domain -/

section ChartZ

variable {K : Type u} [Field K] (a b : K)

/-- The chart equation `y² − x³ − a x − b` over a field. -/
abbrev fZ : MvPolynomial {j : Fin 3 // j ≠ 2} K := X zy ^ 2 + C (-1) * X zx ^ 3 + C (-a) * X zx + C (-b)

/-- The coordinate ring of `y² = x³ + a x + b`. -/
abbrev CoordW : Type u := (RH.TowerCancellation.shortW a b).toAffine.CoordinateRing

/-- The coordinates `(X, Y)` of the coordinate ring. -/
abbrev coordXY : {j : Fin 3 // j ≠ 2} → CoordW a b :=
  fun j => if j.1 = 0 then AdjoinRoot.of _ Polynomial.X else AdjoinRoot.root _

/-- The Weierstrass polynomial of `y² = x³ + a x + b` evaluated along `i : K[X] → S` at `y`. -/
theorem eval₂_shortW {S : Type u} [CommRing S] (i : Polynomial K →+* S) (y : S) :
    (RH.TowerCancellation.shortW a b).toAffine.polynomial.eval₂ i y =
      y ^ 2 - (i Polynomial.X ^ 3 + i (Polynomial.C a) * i Polynomial.X + i (Polynomial.C b)) := by
  simp only [WeierstrassCurve.Affine.polynomial, RH.TowerCancellation.shortW, Polynomial.eval₂_add,
    Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_add, map_mul, map_pow, map_zero, zero_mul, add_zero]

theorem mk_C_chart {σ : Type} (f : MvPolynomial σ K) (r : K) :
    Ideal.Quotient.mk (Ideal.span {f}) (C r) = algebraMap K _ r := by
  rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]

theorem eval_fZ_coord :
    eval₂ ((AdjoinRoot.of (RH.TowerCancellation.shortW a b).toAffine.polynomial).comp Polynomial.C) (coordXY a b)
      (fZ a b) = 0 := by
  have h0 := AdjoinRoot.eval₂_root (RH.TowerCancellation.shortW a b).toAffine.polynomial
  rw [eval₂_shortW] at h0
  simp [fZ, coordXY]
  linear_combination h0

/-- `x ↦ X`, `y ↦ Y`: the chart ring to the coordinate ring. -/
def toCoord : (MvPolynomial {j : Fin 3 // j ≠ 2} K ⧸ Ideal.span {fZ a b}) →+* CoordW a b :=
  Ideal.Quotient.lift _ (eval₂Hom ((AdjoinRoot.of _).comp Polynomial.C) (coordXY a b)) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨c, rfl⟩ := hp
    rw [map_mul, coe_eval₂Hom, eval_fZ_coord, zero_mul])

theorem eval_poly_chart :
    (RH.TowerCancellation.shortW a b).toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial {j : Fin 3 // j ≠ 2} K ⧸ Ideal.span {fZ a b}))
        (Ideal.Quotient.mk _ (X zx))) (Ideal.Quotient.mk _ (X zy)) = 0 := by
  have hf : Ideal.Quotient.mk (Ideal.span {fZ a b})
      (X zy ^ 2 + C (-1) * X zx ^ 3 + C (-a) * X zx + C (-b)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [eval₂_shortW]
  simp only [map_add, map_mul, map_pow, mk_C_chart, map_neg, map_one] at hf
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
  linear_combination hf

/-- The coordinate ring back to the chart ring. -/
def ofCoord : CoordW a b →+* (MvPolynomial {j : Fin 3 // j ≠ 2} K ⧸ Ideal.span {fZ a b}) :=
  AdjoinRoot.lift _ _ (eval_poly_chart a b)

theorem ofCoord_toCoord (q : MvPolynomial {j : Fin 3 // j ≠ 2} K ⧸ Ideal.span {fZ a b}) :
    ofCoord a b (toCoord a b q) = q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  change ((ofCoord a b).comp ((toCoord a b).comp (Ideal.Quotient.mk _))) p = Ideal.Quotient.mk _ p
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, toCoord, Ideal.Quotient.lift_mk, coe_eval₂Hom, eval₂_C,
      RingHom.comp_apply, ofCoord, AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, mk_C_chart]
  · rintro ⟨j, hj⟩
    fin_cases j
    · simp [toCoord, ofCoord, coordXY]
    · simp [toCoord, ofCoord, coordXY]
    · exact absurd rfl hj

/-- **`K[x, y]/(y² − x³ − a x − b)` is a domain** over every field: it embeds in the coordinate ring of
`y² = x³ + a x + b`, a domain (Mathlib's `WeierstrassCurve.Affine.CoordinateRing`). -/
theorem isDomain_chartZ (f : MvPolynomial {j : Fin 3 // j ≠ 2} K) (hf : f = fZ a b) :
    IsDomain (MvPolynomial {j : Fin 3 // j ≠ 2} K ⧸ Ideal.span {f}) := by
  subst hf
  exact Function.Injective.isDomain (toCoord a b)
    (Function.LeftInverse.injective (g := ofCoord a b) (ofCoord_toCoord a b))

end ChartZ

/-! ## The chart `Y = 1` over a field: `z` is a non-zero-divisor of `K[x, z]/(z − x³ − a x z² − b z³)` -/

section ChartY

variable {K : Type u} [Field K] (a b : K)

/-- The chart equation `z − x³ − a x z² − b z³` over a field. -/
abbrev fY : MvPolynomial {j : Fin 3 // j ≠ 1} K :=
  X yz + C (-1) * X yx ^ 3 + C (-a) * (X yx * X yz ^ 2) + C (-b) * X yz ^ 3

/-- `z ∤ z − x³ − a x z² − b z³`: at `(x, z) = (1, 0)` the right side is `−1`. -/
theorem not_X_dvd_fY : ¬ (X yz ∣ fY a b) := by
  rintro ⟨r, hr⟩
  have h := congrArg (eval (fun j : {j : Fin 3 // j ≠ 1} => if j.1 = 0 then (1 : K) else 0)) hr
  simp [fY] at h

/-- **`z` is a non-zero-divisor of `K[x, z]/(z − x³ − a x z² − b z³)`**: `z` is prime in `K[x, z]` and does not divide
the equation. -/
theorem mk_X_yz_mul_eq_zero (f : MvPolynomial {j : Fin 3 // j ≠ 1} K) (hf : f = fY a b)
    (s : MvPolynomial {j : Fin 3 // j ≠ 1} K ⧸ Ideal.span {f})
    (h : Ideal.Quotient.mk _ (X yz) * s = 0) : s = 0 := by
  subst hf
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨q, hq⟩ := h
  have hdvd : X yz ∣ fY a b * q := ⟨g, hq.symm⟩
  rcases (MvPolynomial.X_prime (R := K) (i := yz)).dvd_or_dvd hdvd with h1 | ⟨q', rfl⟩
  · exact absurd h1 (not_X_dvd_fY a b)
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨q', ?_⟩
    apply mul_left_cancel₀ (X_ne_zero (R := K) yz)
    rw [hq]
    ring

end ChartY

/-! ## The two charts of the fibre `E ×_U Spec K` -/

section Charts

variable (k : Type u) [Field k]

/-- The chart `D₊(T̄ᵢ)` of `E` as an `R`-algebra, through `R → S₀ → S_{(T̄ᵢ)}`. -/
abbrev chartAlgebra (i : Fin 3) : Algebra (Coord k) (Away (curveGrading k) (coordT k i)) :=
  (chartStr k i).toAlgebra

attribute [local instance] chartAlgebra

/-- `chartE` as an isomorphism of `R`-algebras. -/
def chartAlgE (i : Fin 3) :
    HypRing (setOneHom (Coord k) 2 i (cubic k)) ≃ₐ[Coord k] Away (curveGrading k) (coordT k i) :=
  AlgEquiv.ofRingEquiv (f := chartE k i) (chartE_algebraMap k i)

/-- The chart ring as `R[Y_j : j ≠ i]/(F|_{Tᵢ = 1})`, as `R`-algebras. -/
def chartQuotAlgE (i : Fin 3) :
    Away (curveGrading k) (coordT k i) ≃ₐ[Coord k]
      MvPolynomial {j : Fin 3 // j ≠ i} (Coord k) ⧸ Ideal.span {setOneHom (Coord k) 2 i (cubic k)} :=
  (chartAlgE k i).symm.trans (Ideal.quotientEquivAlgOfEq (Coord k) (span_range_unit _))

variable (K : Type u) [Field K] [Algebra (Coord k) K]

/-- **The chart `D₊(T̄ᵢ)` of the fibre over `K`**: `S_{(T̄ᵢ)} ⊗_R K ≃ K[Y_j : j ≠ i]/(F|_{Tᵢ = 1})` (`chartQuotEquiv`,
then the port's `MvPolynomial.quotientSpanTensorRingEquiv`). -/
def chartTensorEquiv (i : Fin 3) :
    Away (curveGrading k) (coordT k i) ⊗[Coord k] K ≃+*
      MvPolynomial {j : Fin 3 // j ≠ i} K ⧸
        Ideal.span {(setOneHom (Coord k) 2 i (cubic k)).map (algebraMap (Coord k) K)} :=
  (Algebra.TensorProduct.congr (chartQuotAlgE k i) AlgEquiv.refl).toRingEquiv.trans
    (MvPolynomial.quotientSpanTensorRingEquiv (Coord k) _ K _)

/-- The port's `quotientSpanTensorRingEquiv` on `[p] ⊗ 1`. -/
theorem quotientSpanTensorRingEquiv_mk_tmul_one {D : Type u} [CommRing D] {ι : Type} {L : Type u} [CommRing L]
    [Algebra D L] (P p : MvPolynomial ι D) :
    MvPolynomial.quotientSpanTensorRingEquiv D ι L P (Ideal.Quotient.mk _ p ⊗ₜ 1) =
      Ideal.Quotient.mk _ (p.map (algebraMap D L)) := by
  simp [MvPolynomial.quotientSpanTensorRingEquiv]

theorem chartQuotAlgE_chartE (i : Fin 3) (p : MvPolynomial {j : Fin 3 // j ≠ i} (Coord k)) :
    chartQuotAlgE k i (chartE k i (Ideal.Quotient.mk _ p)) = Ideal.Quotient.mk _ p := by
  have h1 : (chartAlgE k i).symm (chartE k i (Ideal.Quotient.mk _ p)) = Ideal.Quotient.mk _ p :=
    (chartAlgE k i).symm_apply_apply _
  simp only [chartQuotAlgE, AlgEquiv.trans_apply, h1, Ideal.quotientEquivAlgOfEq_mk]

theorem chartTensorEquiv_tmul_one (i : Fin 3) (p : MvPolynomial {j : Fin 3 // j ≠ i} (Coord k)) :
    chartTensorEquiv k K i (chartE k i (Ideal.Quotient.mk _ p) ⊗ₜ 1) =
      Ideal.Quotient.mk _ (p.map (algebraMap (Coord k) K)) := by
  change MvPolynomial.quotientSpanTensorRingEquiv (Coord k) _ K _
    (Algebra.TensorProduct.congr (chartQuotAlgE k i) AlgEquiv.refl (chartE k i (Ideal.Quotient.mk _ p) ⊗ₜ 1)) = _
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  simp only [AlgEquiv.coe_toAlgHom, chartQuotAlgE_chartE, AlgEquiv.coe_refl, id_eq,
    quotientSpanTensorRingEquiv_mk_tmul_one]

/-- Over `K` the chart `Z = 1` has equation `y² − x³ − a x − b` with `(a, b)` the image of `(A, B)`. -/
theorem map_setOne_Z : (setOneHom (Coord k) 2 2 (cubic k)).map (algebraMap (Coord k) K) =
    fZ (algebraMap (Coord k) K (coordA k)) (algebraMap (Coord k) K (coordB k)) := by
  rw [setOne_cubic_Z]
  simp [fZ]

/-- Over `K` the chart `Y = 1` has equation `z − x³ − a x z² − b z³`. -/
theorem map_setOne_Y : (setOneHom (Coord k) 2 1 (cubic k)).map (algebraMap (Coord k) K) =
    fY (algebraMap (Coord k) K (coordA k)) (algebraMap (Coord k) K (coordB k)) := by
  rw [setOne_cubic_Y]
  simp [fY]

/-- **The chart `D₊(Z̄)` of the fibre over a field `K` is a domain.** -/
theorem isDomain_chartTensor_Z : IsDomain (Away (curveGrading k) (coordT k 2) ⊗[Coord k] K) := by
  have := isDomain_chartZ (algebraMap (Coord k) K (coordA k)) (algebraMap (Coord k) K (coordB k)) _
    (map_setOne_Z k K)
  exact Function.Injective.isDomain (chartTensorEquiv k K 2) (chartTensorEquiv k K 2).injective

/-- **`z ⊗ 1` is a non-zero-divisor of the chart `D₊(Ȳ)` of the fibre over a field `K`.** -/
theorem tZ_tmul_one_mul_eq_zero (s : Away (curveGrading k) (coordT k 1) ⊗[Coord k] K)
    (h : (tZ k ⊗ₜ[Coord k] (1 : K)) * s = 0) : s = 0 := by
  have key : chartTensorEquiv k K 1 (tZ k ⊗ₜ 1) = Ideal.Quotient.mk _ (X yz) := by
    have := chartTensorEquiv_tmul_one k K 1 (X yz)
    rwa [chartE_one_yz, MvPolynomial.map_X] at this
  have h' := congrArg (chartTensorEquiv k K 1) h
  rw [map_mul, map_zero, key] at h'
  exact (chartTensorEquiv k K 1).map_eq_zero_iff.1
    (mk_X_yz_mul_eq_zero (algebraMap (Coord k) K (coordA k)) (algebraMap (Coord k) K (coordB k))
      ((setOneHom (Coord k) 2 1 (cubic k)).map (algebraMap (Coord k) K)) (map_setOne_Y k K)
      (chartTensorEquiv k K 1 s) h')

/-! ## The fibre `E ×_U Spec K` is irreducible -/

/-- The fibre `E ×_U Spec K` of the universal curve over a field-valued point `R → K` of `U`. -/
abbrev fibreK : Scheme.{u} := pullback (toU k) (Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K)))

/-- The projection `E ×_U Spec K → E`, written into `Proj (R[X, Y, Z]/(F))`. -/
def fibreFst : fibreK k K ⟶ AlgebraicGeometry.Proj (curveGrading k) :=
  pullback.fst (toU k) (Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K)))

/-- **The chart `Spec (S_{(T̄ᵢ)} ⊗_R K)` of the fibre** is the base change of the chart `D₊(T̄ᵢ) ⊆ E`: the square with
`Spec(S_{(T̄ᵢ)} ⊗_R K) → Spec S_{(T̄ᵢ)}`, `awayι`, the projection `E ×_U Spec K → E` is a pullback (Mathlib's
`isPushout_tensorProduct` and `IsPullback.of_right'`). -/
theorem exists_chart (i : Fin 3) :
    ∃ g : Spec (.of (Away (curveGrading k) (coordT k i) ⊗[Coord k] K)) ⟶ fibreK k K,
      IsPullback g (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)) (fibreFst k K)
        (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos) := by
  have s : IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        K →+* Away (curveGrading k) (coordT k i) ⊗[Coord k] K)))
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K)))
      (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos ≫ toU' k) := by
    rw [awayι_toU]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct (Coord k) _ K)).flip
  have t : IsPullback (pullback.snd (toU k) (Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K))))
      (fibreFst k K) (Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K))) (toU' k) :=
    (IsPullback.of_hasPullback (toU k) _).flip
  exact ⟨_, IsPullback.of_right' s t⟩

end Charts

/-- A base change of an open immersion `ι` along `f` has image `f⁻¹(range ι)`. -/
theorem range_of_isPullback {W X Y Z : Scheme.{u}} {g : W ⟶ X} {v : W ⟶ Y} {f : X ⟶ Z} {ι : Y ⟶ Z}
    (hι : IsOpenImmersion ι) (h : IsPullback g v f ι) : Set.range g = f ⁻¹' Set.range ι := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨v w, by rw [← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply]⟩
  · intro hx
    have hx' : x ∈ Set.range (pullback.fst f ι) := by
      rw [IsOpenImmersion.range_pullbackFst]
      exact hx
    obtain ⟨y, rfl⟩ := hx'
    refine ⟨h.isoPullback.inv y, ?_⟩
    have e : g (h.isoPullback.inv y) = (h.isoPullback.hom ≫ pullback.fst f ι) (h.isoPullback.inv y) := by
      rw [h.isoPullback_hom_fst]
    rw [e, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]

/-- The basic open `D(t)` of a non-zero-divisor `t` is dense in `Spec T`. -/
theorem dense_basicOpen {T : Type u} [CommRing T] (t : T) (ht : ∀ s, t * s = 0 → s = 0) :
    Dense (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum T)) := by
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away t) t]
  change DenseRange _
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  intro x hx
  have hmem : t ∈ nonZeroDivisors T := mem_nonZeroDivisors_iff_left.2 ht
  have hinj := IsLocalization.injective (M := Submonoid.powers t) (S := Localization.Away t)
    (Submonoid.powers_le.2 hmem)
  have hx0 : x = 0 := hinj (by rw [map_zero]; exact hx)
  rw [hx0]
  exact Ideal.zero_mem _

/-- `dense_basicOpen` on the scheme `Spec T`. -/
theorem dense_basicOpen_spec {T : Type u} [CommRing T] (t : T) (ht : ∀ s, t * s = 0 → s = 0) :
    Dense ((PrimeSpectrum.basicOpen t : Set (PrimeSpectrum T)) : Set (Spec (.of T))) :=
  dense_basicOpen t ht

section Fibre

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra (Coord k) K]

attribute [local instance] chartAlgebra

/-- **The fibre of the universal curve over every field-valued point of `U` is irreducible.** The chart `D₊(Z̄)` of the
fibre is `Spec` of the domain `K[x, y]/(y² − x³ − a x − b)`, so its image is irreducible; the chart `D₊(Ȳ)` is
`Spec K[x, z]/(z − x³ − a x z² − b z³)`, in which `z` is a non-zero-divisor, so `D(z)` is dense there, and `D(z)` lies
in `D₊(Z̄)`; the two charts cover. So the closure of the irreducible image of `D₊(Z̄)` is the whole fibre. -/
theorem irreducibleSpace_fibreK : IrreducibleSpace (fibreK k K) := by
  obtain ⟨gZ, hZ⟩ := exists_chart k K 2
  obtain ⟨gY, hY⟩ := exists_chart k K 1
  have rZ : Set.range gZ = fibreFst k K ⁻¹' (Proj.basicOpen (curveGrading k) (coordT k 2) : Set _) := by
    rw [range_of_isPullback (inferInstance : IsOpenImmersion
      (Proj.awayι (curveGrading k) (coordT k 2) (coordT_mem k 2) one_pos)) hZ, ← Scheme.Hom.coe_opensRange,
      Proj.opensRange_awayι]
  have rY : Set.range gY = fibreFst k K ⁻¹' (Proj.basicOpen (curveGrading k) (coordT k 1) : Set _) := by
    rw [range_of_isPullback (inferInstance : IsOpenImmersion
      (Proj.awayι (curveGrading k) (coordT k 1) (coordT_mem k 1) one_pos)) hY, ← Scheme.Hom.coe_opensRange,
      Proj.opensRange_awayι]
  have := isDomain_chartTensor_Z k K
  have : IrreducibleSpace (Spec (.of (Away (curveGrading k) (coordT k 2) ⊗[Coord k] K))) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum _))
  have hirr : IsIrreducible (Set.range gZ) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ gZ.continuous.continuousOn
  set B : Set (Spec (.of (Away (curveGrading k) (coordT k 1) ⊗[Coord k] K))) :=
    (PrimeSpectrum.basicOpen (tZ k ⊗ₜ[Coord k] (1 : K)) :
      Set (PrimeSpectrum (Away (curveGrading k) (coordT k 1) ⊗[Coord k] K))) with hB
  have hBd : Dense B := dense_basicOpen_spec _ (tZ_tmul_one_mul_eq_zero k K)
  have hsub : gY '' B ⊆ Set.range gZ := by
    rintro _ ⟨q, hq, rfl⟩
    rw [rZ]
    change fibreFst k K (gY q) ∈ Proj.basicOpen (curveGrading k) (coordT k 2)
    rw [← Scheme.Hom.comp_apply, hY.w, Scheme.Hom.comp_apply, awayι_one_mem_Z_iff]
    exact hq
  have hcl : closure (Set.range gZ) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : fibreFst k K x ∈ Proj.basicOpen (curveGrading k) (coordT k 2)
    · exact subset_closure (by rw [rZ]; exact hx)
    · have hxY : x ∈ Set.range gY := by
        rw [rY]
        exact mem_Y_of_not_mem_Z k _ hx
      obtain ⟨q, rfl⟩ := hxY
      have hq : q ∈ closure B := hBd q
      exact closure_mono hsub (image_closure_subset_closure_image gY.continuous ⟨q, hq, rfl⟩)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← hcl]
  exact hirr.closure

end Fibre

/-! ## Every fibre of `E → U` is geometrically irreducible -/

section Main

variable (k : Type u) [Field k]

/-- **`E → U` is geometrically irreducible**: for every field `K` and every point `Spec K → U` the fibre
`E ×_U Spec K` is irreducible. No hypothesis on `k`; the characteristic-two fibres are singular
(`singular_fibre_char_two`) but still irreducible. -/
theorem geometricallyIrreducible_toU : GeometricallyIrreducible (toU k) := by
  refine ⟨?_⟩
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  exact irreducibleSpace_fibreK k K

/-- **`UnivFibreGeomIrred k` holds for every field `k`**: each fibre `E_φ = E ×_U Spec F` is the base change of a
geometrically irreducible morphism (Mathlib's `GeometricallyIrreducible` is stable under base change). -/
theorem univFibreGeomIrred : UnivFibreGeomIrred k := by
  intro F _ _ _ φ
  have := geometricallyIrreducible_toU k
  exact (inferInstance : GeometricallyIrreducible
    (pullback.snd (toU k) (Spec.map (CommRingCat.ofHom φ.toRingHom))))

end Main

section Tower

open ComplexConjugate Finset RH.TowerCancellation RH.WeilDischarge RH.WeilHodge

/-- **Tau's tower sum over the universal curve `E → U`, with no hypothesis.** For `p ≥ 5` and `n ≥ 1`: the fibres
`E_φ` of `E` over the points `φ` of `U(𝔽_{pⁿ})` have Weil multisets, and for any choice of them
`A_φ 1 = {π_φ, π̄_φ}`, `‖π_φ‖ = √(pⁿ)`, and `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`, the sum of the traces of
Frobenius on `Sym¹⁰ H¹` of the fibres. -/
theorem towerSum_eq_sum_sym10_H1_univ_irred {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : n ≠ 0) :
    (∃ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
        ∀ φ, WeilMultisets (GaloisField p n) (EFibre (ZMod p) (GaloisField p n) φ) 1 (A φ)) ∧
    ∀ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
      (∀ φ, WeilMultisets (GaloisField p n) (EFibre (ZMod p) (GaloisField p n) φ) 1 (A φ)) →
      ∃ π : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℂ,
        (∀ φ, A φ 1 = {π φ, conj (π φ)} ∧ ‖π φ‖ = √((p : ℝ) ^ n)) ∧
        (towerSum p n : ℂ) = ∑ᶠ φ, ∑ s ∈ range 11, π φ ^ s * conj (π φ) ^ (10 - s) :=
  towerSum_eq_sum_sym10_H1_univ_count hp hn (univFibreGeomIrred (ZMod p))

end Tower

end RH.WeilFamily
