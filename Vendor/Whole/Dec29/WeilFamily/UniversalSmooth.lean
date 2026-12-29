import Vendor.Whole.Dec29.WeilFamily.UniversalScheme
import Vendor.Whole.Dec29.WeilFamily.QuotientChart
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
import StacksFrontier.AlgebraicGeometry.ProjQuotientChartIdeal.Basic

/-!
# The universal curve `E → U` is smooth of relative dimension one

Tom, 2026-12-29: "build the universal curve for tau too".

`E = Proj (R[X, Y, Z]/(Y²Z − X³ − AXZ² − BZ³))`, `R = k[A, B][1/(4A³ + 27B²)]` (`UniversalScheme.lean`).

* `iSup_basicOpen_YZ`: `E = D₊(Ȳ) ∪ D₊(Z̄)` (`X̄³ ∈ (Ȳ, Z̄)`, `coordT_zero_pow`);
* the charts are the hypersurfaces `R[x, y]/(y² − x³ − Ax − B)` and `R[x, z]/(z − x³ − Axz² − Bz³)`
  (`chartQuotEquiv`, `QuotientChart.lean`; `setOne_cubic_Z`, `setOne_cubic_Y`);
* `span_pderiv_Z`, `span_pderiv_Y`: on each chart the partial derivatives generate the unit ideal, by explicit
  certificates `2Δ = Σ cⱼ ∂f/∂xⱼ + c f` checked by `linear_combination`; only `2 ≠ 0` is used, not `3 ≠ 0`;
* `smooth_chart`: so each chart is smooth of relative dimension one over `U` (`HypersurfaceSmooth.lean`);
* **`smoothOfRelativeDimension_toU`**: `E → U` is smooth of relative dimension one when `2 ≠ 0` in `k`;
  `smooth_isProper_toU`: smooth and proper, the hypotheses of the port's Tag 0GKD.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial Stacks.RingTheory.HomogeneousQuotient
  Stacks.AlgebraicGeometry.ProjPolyChart HomogeneousLocalization

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

/-! ## The two charts: `Z = 1` and `Y = 1` -/

/-- The affine coordinates of the chart `Z = 1`. -/
abbrev zx : {j : Fin 3 // j ≠ 2} := ⟨0, by decide⟩
abbrev zy : {j : Fin 3 // j ≠ 2} := ⟨1, by decide⟩
/-- The affine coordinates of the chart `Y = 1`. -/
abbrev yx : {j : Fin 3 // j ≠ 1} := ⟨0, by decide⟩
abbrev yz : {j : Fin 3 // j ≠ 1} := ⟨2, by decide⟩

/-- The equation of the chart `Z = 1`: `y² − x³ − A x − B`. -/
theorem setOne_cubic_Z : setOneHom (Coord k) 2 2 (cubic k) =
    X (zy) ^ 2 + C (-1) * X zx ^ 3 + C (-coordA k) * X zx + C (-coordB k) := by
  have h0 : setOneHom (Coord k) 2 2 (X 0) = X zx := setOneHom_X_ne (Coord k) 2 2 zx
  have h1 : setOneHom (Coord k) 2 2 (X 1) = X zy := setOneHom_X_ne (Coord k) 2 2 zy
  simp only [cubic, map_add, map_mul, map_pow, setOneHom_C, h0, h1, setOneHom_X_self]
  ring

/-- The equation of the chart `Y = 1`: `z − x³ − A x z² − B z³`. -/
theorem setOne_cubic_Y : setOneHom (Coord k) 2 1 (cubic k) =
    X yz + C (-1) * X yx ^ 3 + C (-coordA k) * (X yx * X yz ^ 2) + C (-coordB k) * X yz ^ 3 := by
  have h0 : setOneHom (Coord k) 2 1 (X 0) = X yx := setOneHom_X_ne (Coord k) 2 1 yx
  have h2 : setOneHom (Coord k) 2 1 (X 2) = X yz := setOneHom_X_ne (Coord k) 2 1 yz
  simp only [cubic, map_add, map_mul, map_pow, setOneHom_C, h0, h2, setOneHom_X_self]
  ring

theorem isUnit_two_disc (h2 : (2 : k) ≠ 0) : IsUnit (2 * (4 * coordA k ^ 3 + 27 * coordB k ^ 2)) := by
  refine IsUnit.mul ?_ (isUnit_disc k)
  have : (2 : Coord k) = algebraMap k (Coord k) 2 := by rw [map_ofNat]
  rw [this]
  exact (isUnit_iff_ne_zero.2 h2).map _

/-- **The chart `Z = 1` is smooth**: `∂/∂x` and `∂/∂y` of `y² − x³ − Ax − B` generate the unit ideal of
`R[x, y]/(y² − x³ − Ax − B)`, by `2Δ = 2(−6Ax² + 9Bx − 4A²)·(−3x² − A) − (18Ax − 27B) y·(2y) + 2(18Ax − 27B)·(y² − x³ − Ax − B)`. -/
theorem span_pderiv_Z (h2 : (2 : k) ≠ 0) :
    Ideal.span (Set.range (pderivClass (setOneHom (Coord k) 2 2 (cubic k)))) = ⊤ := by
  set f := setOneHom (Coord k) 2 2 (cubic k) with hf
  let q : MvPolynomial {j : Fin 3 // j ≠ 2} (Coord k) →+* HypRing f := Ideal.Quotient.mk _
  have hrel : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(), rfl⟩)
  have htx : pderivClass f zx = -3 * q (X zx) ^ 2 - q (C (coordA k)) := by
    simp [pderivClass, hf, setOne_cubic_Z, pderiv_X, q, map_ofNat]
    ring
  have hty : pderivClass f zy = 2 * q (X zy) := by
    simp [pderivClass, hf, setOne_cubic_Z, pderiv_X, q, map_ofNat]
  have hrel' : q (X zy) ^ 2 - q (X zx) ^ 3 - q (C (coordA k)) * q (X zx) - q (C (coordB k)) = 0 := by
    have hq : q f = q (X (zy) ^ 2 + C (-1) * X zx ^ 3 + C (-coordA k) * X zx + C (-coordB k)) :=
      congrArg q (by rw [hf, setOne_cubic_Z])
    rw [← hrel, hq]
    simp [q]
    ring
  have hu : IsUnit (2 * (4 * q (C (coordA k)) ^ 3 + 27 * q (C (coordB k)) ^ 2)) := by
    have := (isUnit_two_disc k h2).map (q.comp C)
    simpa [map_ofNat] using this
  refine Ideal.eq_top_of_isUnit_mem _ ?_ hu
  have hid : 2 * (4 * q (C (coordA k)) ^ 3 + 27 * q (C (coordB k)) ^ 2) =
      (2 * (-6 * q (C (coordA k)) * q (X zx) ^ 2 + 9 * q (C (coordB k)) * q (X zx) - 4 * q (C (coordA k)) ^ 2)) *
          pderivClass f zx +
        (-(18 * q (C (coordA k)) * q (X zx) - 27 * q (C (coordB k))) * q (X zy)) * pderivClass f zy := by
    rw [htx, hty]
    linear_combination (2 * (18 * q (C (coordA k)) * q (X zx) - 27 * q (C (coordB k)))) * hrel'
  rw [hid]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨zx, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨zy, rfl⟩))

/-- **The chart `Y = 1` is smooth**: with `f = z − x³ − Axz² − Bz³`,
`2Δ = 2b·∂f/∂x + 2c·∂f/∂z + 2a·f` for
`2a = 24A⁴x + 36A³Bz + 162AB²x + 243B³z`, `2b = −8A⁴x² − 12A³Bxz − 54AB²x² − 81B³xz`,
`2c = −8A⁴xz − 12A³Bz² − 54AB²xz − 81B³z² + 8A³ + 54B²` (a lift of `Δ` to the Jacobian ideal, found by a Gröbner
computation and checked here by `linear_combination`). -/
theorem span_pderiv_Y (h2 : (2 : k) ≠ 0) :
    Ideal.span (Set.range (pderivClass (setOneHom (Coord k) 2 1 (cubic k)))) = ⊤ := by
  set f := setOneHom (Coord k) 2 1 (cubic k) with hf
  let q : MvPolynomial {j : Fin 3 // j ≠ 1} (Coord k) →+* HypRing f := Ideal.Quotient.mk _
  have hrel : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(), rfl⟩)
  have htx : pderivClass f yx = -3 * q (X yx) ^ 2 - q (C (coordA k)) * q (X yz) ^ 2 := by
    simp [pderivClass, hf, setOne_cubic_Y, pderiv_X, q, map_ofNat]
    ring
  have htz : pderivClass f yz = 1 - 2 * q (C (coordA k)) * q (X yx) * q (X yz) -
      3 * q (C (coordB k)) * q (X yz) ^ 2 := by
    simp [pderivClass, hf, setOne_cubic_Y, pderiv_X, q, map_ofNat]
    ring
  have hrel' : q (X yz) - q (X yx) ^ 3 - q (C (coordA k)) * q (X yx) * q (X yz) ^ 2 -
      q (C (coordB k)) * q (X yz) ^ 3 = 0 := by
    have hq : q f = q (X yz + C (-1) * X yx ^ 3 + C (-coordA k) * (X yx * X yz ^ 2) + C (-coordB k) * X yz ^ 3) :=
      congrArg q (by rw [hf, setOne_cubic_Y])
    rw [← hrel, hq]
    simp [q]
    ring
  have hu : IsUnit (2 * (4 * q (C (coordA k)) ^ 3 + 27 * q (C (coordB k)) ^ 2)) := by
    have := (isUnit_two_disc k h2).map (q.comp C)
    simpa [map_ofNat] using this
  refine Ideal.eq_top_of_isUnit_mem _ ?_ hu
  set a := q (C (coordA k))
  set b := q (C (coordB k))
  set x := q (X yx)
  set z := q (X yz)
  have hid : 2 * (4 * a ^ 3 + 27 * b ^ 2) =
      (-8 * a ^ 4 * x ^ 2 - 12 * a ^ 3 * b * x * z - 54 * a * b ^ 2 * x ^ 2 - 81 * b ^ 3 * x * z) * pderivClass f yx +
        (-8 * a ^ 4 * x * z - 12 * a ^ 3 * b * z ^ 2 - 54 * a * b ^ 2 * x * z - 81 * b ^ 3 * z ^ 2 + 8 * a ^ 3 +
          54 * b ^ 2) * pderivClass f yz := by
    rw [htx, htz]
    linear_combination (24 * a ^ 4 * x + 36 * a ^ 3 * b * z + 162 * a * b ^ 2 * x + 243 * b ^ 3 * z) * hrel'
  rw [hid]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨yx, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨yz, rfl⟩))

/-! ## From the charts to `E → U` -/

/-- The homogeneous coordinate `T̄ᵢ` on `E`. -/
abbrev coordT (i : Fin 3) : CurveRing k := Ideal.Quotient.mk (cubicIdeal k).toIdeal (X i)

theorem coordT_mem (i : Fin 3) : coordT k i ∈ curveGrading k 1 :=
  quotientGrading_mk_mem (Grad k) (cubicIdeal k) (X_mem_one (Coord k) 2 i)

/-- `E → U` written on `Proj (R[X, Y, Z]/(F))` itself (`E k` is this `Proj` by definition). -/
abbrev toU' : AlgebraicGeometry.Proj (curveGrading k) ⟶ Spec (.of (Coord k)) :=
  Proj.toSpecZero (curveGrading k) ≫
    Spec.map (CommRingCat.ofHom (R := Coord k) (S := curveGrading k 0) (algebraMap (Coord k) (curveGrading k 0)))

/-- **The chart `Spec S_{(T̄ᵢ)} → U` is smooth of relative dimension one** once the partial derivatives of the
dehomogenised cubic generate the unit ideal of the chart ring. -/
theorem smooth_awayι (i : Fin 3) (hcard : Nat.card {j : Fin 3 // j ≠ i} - 1 = 1)
    (hspan : Ideal.span (Set.range (pderivClass (setOneHom (Coord k) 2 i (cubic k)))) = ⊤) :
    SmoothOfRelativeDimension 1 (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos ≫ toU' k) := by
  have hloc := locally_isStandardSmoothOfRelativeDimension_of_span_pderiv _ hspan
  rw [hcard] at hloc
  rw [toU', Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  let e := chartQuotEquiv (R := Coord k) (n := 2) (I := cubicIdeal k) i rfl (cubic_isHomogeneous k)
  have key : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (e.toRingHom.comp (algebraMap (Coord k) (HypRing (setOneHom (Coord k) 2 i (cubic k))))) :=
    (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _ e hloc
  have heq : (fromZeroRingHom (curveGrading k) (Submonoid.powers (coordT k i))).comp
      (algebraMap (Coord k) (curveGrading k 0)) =
      e.toRingHom.comp (algebraMap (Coord k) (HypRing (setOneHom (Coord k) 2 i (cubic k)))) := by
    refine RingHom.ext fun r => ?_
    exact (chartQuotEquiv_algebraMap (R := Coord k) (n := 2) (I := cubicIdeal k) i rfl
      (cubic_isHomogeneous k) r).symm
  change RingHom.Locally _ ((fromZeroRingHom (curveGrading k) (Submonoid.powers (coordT k i))).comp
      (algebraMap (Coord k) (curveGrading k 0)))
  rw [heq]
  exact key

/-- **On the chart `D₊(T̄ᵢ)` the map `E → U` is smooth of relative dimension one.** -/
theorem smooth_chart (i : Fin 3) (hcard : Nat.card {j : Fin 3 // j ≠ i} - 1 = 1)
    (hspan : Ideal.span (Set.range (pderivClass (setOneHom (Coord k) 2 i (cubic k)))) = ⊤) :
    SmoothOfRelativeDimension 1 ((Proj.basicOpen (curveGrading k) (coordT k i)).ι ≫ toU' k) := by
  have hg := smooth_awayι k i hcard hspan
  have hfac : (Proj.basicOpen (curveGrading k) (coordT k i)).ι ≫ toU' k =
      (Proj.basicOpenIsoSpec (curveGrading k) (coordT k i) (coordT_mem k i) one_pos).hom ≫
        (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos ≫ toU' k) := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hfac]
  have := smoothOfRelativeDimension_comp 0 1
    (Proj.basicOpenIsoSpec (curveGrading k) (coordT k i) (coordT_mem k i) one_pos).hom
    (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos ≫ toU' k)
  simpa using this

/-! ## The cover `E = D₊(Y) ∪ D₊(Z)` -/

/-- The cubic in `S = R[X, Y, Z]/(F)`: `X̄³ = Ȳ²Z̄ − A X̄ Z̄² − B Z̄³`. -/
theorem coordT_zero_pow : coordT k 0 ^ 3 = coordT k 1 ^ 2 * coordT k 2 -
    Ideal.Quotient.mk (cubicIdeal k).toIdeal (C (coordA k)) * (coordT k 0 * coordT k 2 ^ 2) -
    Ideal.Quotient.mk (cubicIdeal k).toIdeal (C (coordB k)) * coordT k 2 ^ 3 := by
  have h : Ideal.Quotient.mk (cubicIdeal k).toIdeal (cubic k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  simp only [cubic, map_add, map_mul, map_pow, map_neg, map_one] at h
  linear_combination -h

/-- The standard opens `D₊(X̄), D₊(Ȳ), D₊(Z̄)` cover `E`: the irrelevant ideal of `S` lies in the image of that of
`R[X, Y, Z]` (the port's `irrelevant_le_map_quotientMk`), which lies in `(X, Y, Z)` (the port's `irrelevant_le_span_X`). -/
theorem iSup_basicOpen_coordT : ⨆ i : Fin 3, Proj.basicOpen (curveGrading k) (coordT k i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  have h1 := Stacks.ProjQuotientChartIdeal.irrelevant_le_map_quotientMk (Grad k) (cubicIdeal k)
  refine le_trans (toIdeal_le_toIdeal_iff.2 h1) ?_
  rw [toIdeal_map_quotientMk]
  refine le_trans (Ideal.map_mono (irrelevant_le_span_X (Coord k) 2)) ?_
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

/-- **`E = D₊(Ȳ) ∪ D₊(Z̄)`**: a point outside both has `Ȳ, Z̄` in its prime, hence `X̄³` (`coordT_zero_pow`), hence `X̄`. -/
theorem iSup_basicOpen_YZ : ⨆ i : Fin 2, Proj.basicOpen (curveGrading k) (coordT k i.succ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ (⨆ i : Fin 3, Proj.basicOpen (curveGrading k) (coordT k i)) := by
    rw [iSup_basicOpen_coordT]; trivial
  rw [TopologicalSpace.Opens.mem_iSup] at hx ⊢
  obtain ⟨j, hj⟩ := hx
  fin_cases j
  · by_contra H
    push Not at H
    have hY := H 0
    have hZ := H 1
    simp only [Proj.mem_basicOpen, not_not] at hY hZ hj
    have hZ' : coordT k 2 ∈ x.asHomogeneousIdeal.toIdeal := hZ
    apply hj
    have hp := x.isPrime
    refine hp.mem_of_pow_mem 3 ?_
    change coordT k 0 ^ 3 ∈ x.asHomogeneousIdeal.toIdeal
    rw [coordT_zero_pow]
    refine sub_mem (sub_mem ?_ ?_) ?_
    · exact Ideal.mul_mem_left _ _ hZ'
    · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hZ' 2 two_pos))
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hZ' 3 three_pos)
  · exact ⟨0, hj⟩
  · exact ⟨1, hj⟩

/-! ## Smoothness of `E → U` -/

/-- **Smoothness of the universal curve, with its hypothesis** (the corrected form of `UnivSmooth`): when `2 ≠ 0` in
`k`, `E → U` is smooth of relative dimension one. In characteristic two `UnivSmooth` fails (`singular_char_two`). -/
def UnivSmoothOdd : Prop := (2 : k) ≠ 0 → SmoothOfRelativeDimension 1 (toU k)

/-- **The universal curve is smooth of relative dimension one over `U`** when `2 ≠ 0` in `k`. -/
theorem smoothOfRelativeDimension_toU (h2 : (2 : k) ≠ 0) : SmoothOfRelativeDimension 1 (toU k) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} 1)
  change SmoothOfRelativeDimension 1 (toU' k)
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension.{u} 1) _ (iSup_basicOpen_YZ k)]
  intro i
  fin_cases i
  · exact smooth_chart k 1 (by rw [Nat.card_eq_fintype_card]; rfl) (span_pderiv_Y k h2)
  · exact smooth_chart k 2 (by rw [Nat.card_eq_fintype_card]; rfl) (span_pderiv_Z k h2)

/-- **`UnivSmoothOdd` holds for every field.** -/
theorem univSmoothOdd : UnivSmoothOdd k := smoothOfRelativeDimension_toU k

/-- **`E → U` is smooth and proper** when `2 ≠ 0` in `k`: the two instance hypotheses `[Smooth f] [IsProper f]` of the
port's Tag 0GKD (`AlgebraicGeometry.isIso_specializationMap_of_smooth_of_isProper_unconditional`). -/
theorem smooth_isProper_toU (h2 : (2 : k) ≠ 0) : Smooth (toU k) ∧ IsProper (toU k) := by
  have := smoothOfRelativeDimension_toU k h2
  exact ⟨SmoothOfRelativeDimension.smooth 1 (toU k), isProper_toU k⟩

end RH.WeilFamily
