import Vendor.Whole.Dec29.WeilFamily.UniversalIrred
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurve
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso

/-!
# Every fibre of `τ`'s universal curve has genus one

Tom, 2026-12-29: "build the universal curve for tau too".

* **`genus_projQuotient_span`**: for a nonzero homogeneous `F ∈ K[T₀, T₁, T₂]` of degree `d` over a field `K`, the
  genus of `Proj (K[T₀, T₁, T₂]/(F))` is `(d − 1)(d − 2)/2`. This is the port's Tag 0BYD engine
  (`finrank_structureSheafCohomology_eq_finrank_twistCohomology_neg`, `finrank_twistCohomology_plane_top`) fed with
  `idealOfClosedSubscheme_spanIdeal`: the homogeneous ideal of `Proj (K[T]/(F)) ⊆ ℙ²_K` is `(F)` for every homogeneous
  `F` (the port's proof of `idealOfClosedSubscheme_planeCubicEmbedding`, which never uses irreducibility).
* **The base change of `Proj`.** For a field `K` over `R = k[A, B][1/Δ]`, `psi : R[X, Y, Z]/(F) → K[X, Y, Z]/(F_K)` and
  `projMapK = Proj.map psi : Proj (K[X, Y, Z]/(F_K)) ⟶ E`. **`isPullback_projMapK`**: the square with `E → U`,
  `Proj (K[X, Y, Z]/(F_K)) → Spec K` and `Spec K → U` is a pullback, i.e. `E ×_U Spec K ≅ Proj (K[X, Y, Z]/(F_K))`
  over `Spec K`. Chart by chart: the chart square of `Proj.map` is a pullback (the port's `isPullback_awayι_projMap`),
  the chart of `E ×_U Spec K` is the base change of the chart of `E` (`exists_chart'`), and the two chart rings are
  identified by `chartTensorEquiv` (`UniversalIrred.lean`) and `chartQuotEquiv` (`QuotientChart.lean`) over `K`, glued
  by the port's `isIso_of_isPullback_cover`.
* **`genus_fibre`**: for every field `K` and every `g : Spec K ⟶ U`, `genus (E ×_U Spec K → Spec K) = 1`. No
  hypothesis: no algebraic closure, no `2 ≠ 0` (a cuspidal or nodal cubic also has arithmetic genus one).

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
  Stacks.AlgebraicGeometry.ProjPolyChart Stacks.RingTheory.HomogeneousQuotient
open scoped TensorProduct

universe u

set_option synthInstance.maxHeartbeats 400000

-- The graded-ring-hom hypotheses of `Proj.map` need one more level of pending instance problems.
set_option maxSynthPendingDepth 3

namespace RH.WeilFamily

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ## The genus of `Proj (K[T₀, T₁, T₂]/(F))` -/

section PlaneCurve

variable {K : Type u} [Field K]

/-- The homogeneous ideal `(F)` of a homogeneous `F ∈ K[T₀, T₁, T₂]`. -/
def spanIdeal {d : ℕ} (F : MvPolynomial (Fin (2 + 1)) K) (hF : F.IsHomogeneous d) :
    HomogeneousIdeal (polyGrading K 2) :=
  ⟨Ideal.span {F}, Ideal.homogeneous_span _ _ (by
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨d, (mem_homogeneousSubmodule d _).2 hF⟩)⟩

theorem spanIdeal_toIdeal {d : ℕ} (F : MvPolynomial (Fin (2 + 1)) K) (hF : F.IsHomogeneous d) :
    (spanIdeal F hF).toIdeal = Ideal.span {F} := rfl

/-- **The homogeneous ideal of `Proj (K[T₀, T₁, T₂]/(F)) ⊆ ℙ²_K` is `(F)`**, for every homogeneous `F`. The inclusion
`(F) ⊆ I(Z)` is the port's `mem_idealOfClosedSubscheme_projQuotientHom`; for the other, an equation `b` has
`F ∣ T₀ᵖ b` and `F ∣ T₁^q b` on two charts (the port's `exists_pow_mul_mem_of_mem_idealOfClosedSubscheme_projQuotientHom`)
and `T₀, T₁` are coprime (the port's `dvd_of_dvd_X_zero_pow_mul_of_dvd_X_one_pow_mul`). -/
theorem idealOfClosedSubscheme_spanIdeal {d : ℕ} (F : MvPolynomial (Fin (2 + 1)) K) (hF : F.IsHomogeneous d) :
    AlgebraicGeometry.ProjectiveSpectrum.Proj.idealOfClosedSubscheme (polyGrading K 2)
        (Stacks.ProjQuotientChartIdeal.projQuotientHom (polyGrading K 2) (spanIdeal F hF)) =
      Ideal.span {F} := by
  have hgen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (2 + 1)) K
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rintro - ⟨n, b, rfl, hzero⟩
    have hb : (b : MvPolynomial (Fin (2 + 1)) K) ∈
        AlgebraicGeometry.ProjectiveSpectrum.Proj.idealOfClosedSubscheme (polyGrading K 2)
          (Stacks.ProjQuotientChartIdeal.projQuotientHom (polyGrading K 2) (spanIdeal F hF)) :=
      AlgebraicGeometry.ProjectiveSpectrum.Proj.mem_idealOfClosedSubscheme _ _ n b hzero
    have hdvd := fun j : Fin (2 + 1) =>
      (Stacks.ProjQuotientChartIdeal.exists_pow_mul_mem_of_mem_idealOfClosedSubscheme_projQuotientHom
        _ (spanIdeal F hF) hgen (MvPolynomial.isHomogeneous_X K j) b hb).imp
      fun _ h => Ideal.mem_span_singleton.mp h
    obtain ⟨p, hp⟩ := hdvd 0
    obtain ⟨q, hq⟩ := hdvd 1
    exact Ideal.mem_span_singleton.mpr
      (Stacks.Curves.InseparableGenus.dvd_of_dvd_X_zero_pow_mul_of_dvd_X_one_pow_mul K hp hq)
  · exact Stacks.ProjQuotientChartIdeal.mem_idealOfClosedSubscheme_projQuotientHom _ (spanIdeal F hF) hgen
      (⟨F, (mem_homogeneousSubmodule d _).2 hF⟩ : polyGrading K 2 d)
      (Ideal.mem_span_singleton_self _)

/-- **The genus of `Proj (K[T₀, T₁, T₂]/(F))` is `(d − 1)(d − 2)/2`** for a nonzero homogeneous `F` of degree `d`: the
port's Tag 0BYD computation, with the ideal identified by `idealOfClosedSubscheme_spanIdeal`. No hypothesis on `F`
beyond `F ≠ 0`. -/
theorem genus_projQuotient_span {d : ℕ} (F : MvPolynomial (Fin (2 + 1)) K) (hF : F.IsHomogeneous d) (h0 : F ≠ 0) :
    genus (Stacks.ProjQuotientChartIdeal.projQuotientHom (polyGrading K 2) (spanIdeal F hF) ≫
      projToSpecCoeff K 2) = (d - 1) * (d - 2) / 2 := by
  have key := Stacks.ProjectiveSpace.Cohomology.finrank_structureSheafCohomology_eq_finrank_twistCohomology_neg
    K 2 1 d (Stacks.ProjQuotientChartIdeal.projQuotientHom (polyGrading K 2) (spanIdeal F hF))
    ⟨F, (mem_homogeneousSubmodule d _).2 hF⟩ h0
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span
      K (2 + 1) _ ⟨F, (mem_homogeneousSubmodule d _).2 hF⟩ (idealOfClosedSubscheme_spanIdeal F hF))
    (Stacks.ProjectiveSpace.Cohomology.isZero_twistCohomology_plane_one K 0)
    (Stacks.ProjectiveSpace.Cohomology.isZero_twistCohomology K 2 0 2 (by norm_num))
  rw [genus_eq_finrank_structureSheafCohomology, key]
  exact Stacks.ProjectiveSpace.Cohomology.finrank_twistCohomology_plane_top K d

end PlaneCurve

/-! ## The cubic over a field-valued point of `U` -/

section Cubic

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra (Coord k) K]

/-- The Weierstrass cubic `Y²Z − X³ − aXZ² − bZ³` over `K`, `(a, b)` the image of `(A, B)`. -/
abbrev cubicK : MvPolynomial (Fin (2 + 1)) K := (cubic k).map (algebraMap (Coord k) K)

theorem cubicK_isHomogeneous : (cubicK k K).IsHomogeneous 3 := (cubic_isHomogeneous k).map _

/-- `F_K(1, 0, 0) = −1`, so `F_K ≠ 0`. -/
theorem cubicK_ne_zero : cubicK k K ≠ 0 := by
  intro h
  have := congrArg (eval (fun j : Fin 3 => if j = 0 then (1 : K) else 0)) h
  simp [cubic] at this

/-- The homogeneous ideal `(F_K)`. -/
abbrev cubicIdealK : HomogeneousIdeal (polyGrading K 2) := spanIdeal (cubicK k K) (cubicK_isHomogeneous k K)

theorem cubicIdealK_toIdeal : (cubicIdealK k K).toIdeal = Ideal.span {cubicK k K} := rfl

/-- The grading of `K[X, Y, Z]/(F_K)`. -/
abbrev gradK : ℕ → Submodule K (MvPolynomial (Fin (2 + 1)) K ⧸ (cubicIdealK k K).toIdeal) :=
  quotientGrading (polyGrading K 2) (cubicIdealK k K)

/-- The plane cubic `Proj (K[X, Y, Z]/(F_K)) ⊆ ℙ²_K`. -/
abbrev iK : AlgebraicGeometry.Proj (gradK k K) ⟶ AlgebraicGeometry.Proj (polyGrading K 2) :=
  Stacks.ProjQuotientChartIdeal.projQuotientHom (polyGrading K 2) (cubicIdealK k K)

/-- Its structure morphism to `Spec K`. -/
abbrev pK : AlgebraicGeometry.Proj (gradK k K) ⟶ Spec (.of K) := iK k K ≫ projToSpecCoeff K 2

/-- **The plane cubic `Proj (K[X, Y, Z]/(F_K))` has genus one**, over every field. -/
theorem genus_pK : genus (pK k K) = 1 :=
  (genus_projQuotient_span (cubicK k K) (cubicK_isHomogeneous k K) (cubicK_ne_zero k K)).trans (by norm_num)

/-- The coordinates `X̄, Ȳ, Z̄` of `K[X, Y, Z]/(F_K)`. -/
abbrev tK (i : Fin 3) : MvPolynomial (Fin (2 + 1)) K ⧸ (cubicIdealK k K).toIdeal :=
  quotPsi K 2 (cubicIdealK k K) (X i)

theorem tK_mem (i : Fin 3) : tK k K i ∈ gradK k K 1 :=
  quotientGrading_mk_mem _ _ (X_mem_one K 2 i)

/-- `R[X, Y, Z]/(F) → K[X, Y, Z]/(F_K)`, coefficientwise. -/
def psiRing : CurveRing k →+* MvPolynomial (Fin (2 + 1)) K ⧸ (cubicIdealK k K).toIdeal :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap (Coord k) K))) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

theorem psiRing_mk (a : MvPolynomial (Fin 3) (Coord k)) :
    psiRing k K (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a.map (algebraMap (Coord k) K)) := rfl

/-- The coefficient change as a map of graded rings. -/
def psiK : curveGrading k →+*ᵍ gradK k K where
  toRingHom := psiRing k K
  map_mem {i x} hx := by
    obtain ⟨a, ha, rfl⟩ := (mem_quotientGrading_iff (Grad k) (cubicIdeal k)).1 hx
    rw [psiRing_mk]
    exact quotientGrading_mk_mem _ _ (IsHomogeneous.map ha _)

theorem psiK_mk (a : MvPolynomial (Fin 3) (Coord k)) :
    psiK k K (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a.map (algebraMap (Coord k) K)) := rfl

theorem psiK_coordT (i : Fin 3) : psiK k K (coordT k i) = tK k K i := by
  rw [psiK_mk, MvPolynomial.map_X]
  rfl

/-- A homogeneous element of positive degree of `K[X, Y, Z]/(F_K)` lies in the ideal generated by the image of the
positive-degree part of `R[X, Y, Z]/(F)`: it is the class of a polynomial in `(X, Y, Z)` (the port's
`homogeneous_mem_span_X`), and `X̄, Ȳ, Z̄` are the images of `coordT`. This is the input of the port's
`irrelevant_le_map_of_mem_span`, which gives Mathlib's hypothesis for `Proj.map psiK`. -/
theorem psiK_span (d : ℕ) (hd : 0 < d) (g : MvPolynomial (Fin (2 + 1)) K ⧸ (cubicIdealK k K).toIdeal)
    (hg : g ∈ gradK k K d) :
    g ∈ Ideal.span (psiK k K '' ⋃ n > 0, (curveGrading k n : Set (CurveRing k))) := by
  obtain ⟨a, ha, rfl⟩ := (mem_quotientGrading_iff (polyGrading K 2) (cubicIdealK k K)).1 hg
  have h1 : a ∈ Ideal.span (Set.range (X : Fin (2 + 1) → MvPolynomial (Fin (2 + 1)) K)) :=
    homogeneous_mem_span_X K 2 hd ha
  have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (cubicIdealK k K).toIdeal) h1
  rw [Ideal.map_span] at h2
  refine Ideal.span_mono ?_ h2
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨coordT k j, Set.mem_biUnion (Set.mem_Ioi.mpr Nat.zero_lt_one) (coordT_mem k j), psiK_coordT k K j⟩

/-- **The comparison morphism** `Proj (K[X, Y, Z]/(F_K)) ⟶ E = Proj (R[X, Y, Z]/(F))`. -/
abbrev projMapK : AlgebraicGeometry.Proj (gradK k K) ⟶ AlgebraicGeometry.Proj (curveGrading k) :=
  AlgebraicGeometry.Proj.map (psiK k K)
    (Stacks.AlgebraicGeometry.ProjShared.irrelevant_le_map_of_mem_span _ _ (psiK k K) (psiK_span k K))

end Cubic

/-! ## The charts -/

section Charts

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra (Coord k) K]

attribute [local instance] chartAlgebra

/-- The chart map `S_{(T̄ᵢ)} → (K[X, Y, Z]/(F_K))_{(T̄ᵢ)}` of `psiK`. -/
def thetaK (i : Fin 3) : Away (curveGrading k) (coordT k i) →+* Away (gradK k K) (tK k K i) :=
  HomogeneousLocalization.map (psiK k K) (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by rw [map_pow, psiK_coordT]⟩)

theorem thetaK_mk (i : Fin 3) (n : ℕ) (a : CurveRing k) (ha : a ∈ curveGrading k (n • 1))
    (ha' : psiK k K a ∈ gradK k K (n • 1)) :
    thetaK k K i (Away.mk (curveGrading k) (coordT_mem k i) n a ha) =
      Away.mk (gradK k K) (tK_mem k K i) n (psiK k K a) ha' := by
  have hmem : psiK k K (coordT k i ^ n) ∈ Submonoid.powers (tK k K i) := ⟨n, by rw [map_pow, psiK_coordT]⟩
  have hLHS : (thetaK k K i (Away.mk (curveGrading k) (coordT_mem k i) n a ha)).val =
      Localization.mk (psiK k K a) ⟨psiK k K (coordT k i ^ n), hmem⟩ := rfl
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, hLHS]
  congr 1
  exact Subtype.ext (show psiK k K (coordT k i ^ n) = tK k K i ^ n by rw [map_pow, psiK_coordT])

/-- The structure map `K → (K[X, Y, Z]/(F_K))_{(T̄ᵢ)}`. -/
def iotaK (i : Fin 3) : K →+* Away (gradK k K) (tK k K i) :=
  (Away.map (quotPsi K 2 (cubicIdealK k K)) (X i)).comp (coeffToAway K 2 i)

/-- `thetaK` against the chart presentations: `S_{(T̄ᵢ)} = R[T]_{(Tᵢ)}/…` and coefficient change. -/
theorem thetaK_awayMap (i : Fin 3) (z : Away (polyGrading (Coord k) 2) (X i)) :
    thetaK k K i (Away.map (quotPsi (Coord k) 2 (cubicIdeal k)) (X i) z) =
      Away.map (quotPsi K 2 (cubicIdealK k K)) (X i) (chartBaseChange (Coord k) 2 (algebraMap (Coord k) K) i z) := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (polyGrading (Coord k) 2) (X_mem_one (Coord k) 2 i) z
  have ha' : MvPolynomial.map (algebraMap (Coord k) K) a ∈ polyGrading K 2 (n • 1) := IsHomogeneous.map ha _
  rw [chartBaseChange_mk (Coord k) 2 (algebraMap (Coord k) K) i n a ha ha',
    Away.map_mk (quotPsi K 2 (cubicIdealK k K)) (X i), Away.map_mk (quotPsi (Coord k) 2 (cubicIdeal k)) (X i)]
  exact thetaK_mk k K i n _ _ _

/-- **`thetaK` on the chart presentation**: `[p] ↦ [p_K]`. -/
theorem thetaK_chartE (i : Fin 3) (p : MvPolynomial {j : Fin 3 // j ≠ i} (Coord k)) :
    thetaK k K i (chartE k i (Ideal.Quotient.mk _ p)) =
      chartQuotHom K 2 (cubicIdealK k K) i (p.map (algebraMap (Coord k) K)) := by
  rw [chartE_mk]
  simp only [chartQuotHom, RingHom.comp_apply]
  rw [thetaK_awayMap, chartBaseChange_chartHom]

/-- `Tᵢ ↦ 1` commutes with coefficient change. -/
theorem setOneHom_map {R R' : Type u} [CommRing R] [CommRing R'] (c : R →+* R') (n : ℕ) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) R) :
    (setOneHom R n i P).map c = setOneHom R' n i (P.map c) := by
  have h : (MvPolynomial.map c).comp (setOneHom R n i) = (setOneHom R' n i).comp (MvPolynomial.map c) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [setOneHom_C]
    · by_cases hj : j = i
      · subst hj
        simp [setOneHom_X_self]
      · have h1 := setOneHom_X_ne R n i ⟨j, hj⟩
        have h2 := setOneHom_X_ne R' n i ⟨j, hj⟩
        simp only [RingHom.comp_apply, MvPolynomial.map_X] at h1 h2 ⊢
        rw [h1, h2, MvPolynomial.map_X]
  exact congrArg (fun f => f P) h

theorem span_setOne_map (i : Fin 3) :
    Ideal.span {(setOneHom (Coord k) 2 i (cubic k)).map (algebraMap (Coord k) K)} =
      Ideal.span (Set.range fun _ : Unit => setOneHom K 2 i (cubicK k K)) := by
  rw [span_range_unit, setOneHom_map]

/-- **The chart ring of the fibre is the chart ring of the plane cubic over `K`**:
`S_{(T̄ᵢ)} ⊗_R K ≃ K[Y_j : j ≠ i]/(F_K|_{Tᵢ = 1}) ≃ (K[X, Y, Z]/(F_K))_{(T̄ᵢ)}`
(`chartTensorEquiv`, then `chartQuotEquiv` over `K`). -/
def chartPsi (i : Fin 3) : Away (curveGrading k) (coordT k i) ⊗[Coord k] K ≃+* Away (gradK k K) (tK k K i) :=
  (chartTensorEquiv k K i).trans ((Ideal.quotEquivOfEq (span_setOne_map k K i)).trans
    (chartQuotEquiv (R := K) (n := 2) (I := cubicIdealK k K) i (cubicIdealK_toIdeal k K) (cubicK_isHomogeneous k K)))

/-- On `S_{(T̄ᵢ)}`, `chartPsi` is `thetaK`. -/
theorem chartPsi_includeLeft (i : Fin 3) :
    (chartPsi k K i).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom = thetaK k K i := by
  refine RingHom.ext fun a => ?_
  obtain ⟨q, rfl⟩ := (chartE k i).surjective a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, thetaK_chartE]
  change chartQuotEquiv (R := K) (n := 2) (I := cubicIdealK k K) i (cubicIdealK_toIdeal k K)
    (cubicK_isHomogeneous k K)
    (Ideal.quotEquivOfEq (span_setOne_map k K i) (chartTensorEquiv k K i (chartE k i (Ideal.Quotient.mk _ p) ⊗ₜ 1))) = _
  rw [chartTensorEquiv_tmul_one, Ideal.quotEquivOfEq_mk]
  rfl

/-- The port's `quotientSpanTensorRingEquiv` on `1 ⊗ b`. -/
theorem quotientSpanTensorRingEquiv_one_tmul {D : Type u} [CommRing D] {ι : Type} {L : Type u} [CommRing L]
    [Algebra D L] (P : MvPolynomial ι D) (b : L) :
    MvPolynomial.quotientSpanTensorRingEquiv D ι L P (1 ⊗ₜ b) = Ideal.Quotient.mk _ (C b) := by
  simp only [MvPolynomial.quotientSpanTensorRingEquiv]
  simp only [RingEquiv.trans_apply]
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {P}))]
  change Ideal.quotientEquiv _ _ _ _ (Algebra.TensorProduct.quotientTensorEquiv D L (MvPolynomial ι D) (Ideal.span {P})
    (Ideal.Quotient.mk (Ideal.span {P}) 1 ⊗ₜ[D] b)) = _
  rw [Algebra.TensorProduct.quotientTensorEquiv_apply_tmul, Ideal.quotientEquiv_mk, RingEquiv.trans_apply]
  change Ideal.Quotient.mk _ (algebraTensorAlgEquiv D L (Algebra.TensorProduct.comm D (MvPolynomial ι D) L
    (1 ⊗ₜ[D] b))) = _
  rw [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, map_one,
    MvPolynomial.smul_eq_C_mul, mul_one]

theorem chartTensorEquiv_one_tmul (i : Fin 3) (b : K) :
    chartTensorEquiv k K i (1 ⊗ₜ b) = Ideal.Quotient.mk _ (C b) := by
  change MvPolynomial.quotientSpanTensorRingEquiv (Coord k) _ K _
    (Algebra.TensorProduct.congr (chartQuotAlgE k i) AlgEquiv.refl (1 ⊗ₜ b)) = _
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_refl, id_eq, quotientSpanTensorRingEquiv_one_tmul]

/-- On `K`, `chartPsi` is the structure map `iotaK`. -/
theorem chartPsi_includeRight (i : Fin 3) :
    (chartPsi k K i).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom = iotaK k K i := by
  refine RingHom.ext fun b => ?_
  change chartQuotEquiv (R := K) (n := 2) (I := cubicIdealK k K) i (cubicIdealK_toIdeal k K)
    (cubicK_isHomogeneous k K)
    (Ideal.quotEquivOfEq (span_setOne_map k K i) (chartTensorEquiv k K i (1 ⊗ₜ b))) = _
  rw [chartTensorEquiv_one_tmul, Ideal.quotEquivOfEq_mk]
  change chartQuotHom K 2 (cubicIdealK k K) i (C b) = _
  simp only [chartQuotHom, iotaK, RingHom.comp_apply, chartHom_C]

/-- The chart of the fibre `E ×_U Spec K` over `D₊(T̄ᵢ)`, with both legs. -/
theorem exists_chart' (i : Fin 3) :
    ∃ g : Spec (.of (Away (curveGrading k) (coordT k i) ⊗[Coord k] K)) ⟶ fibreK k K,
      IsPullback g (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)) (fibreFst k K)
        (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos) ∧
      g ≫ pullback.snd (toU k) (Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K))) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
          K →+* Away (curveGrading k) (coordT k i) ⊗[Coord k] K)) := by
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
  exact ⟨_, IsPullback.of_right' s t, IsPullback.lift_fst _ _ _ _⟩

/-- On the chart `D₊(T̄ᵢ)` of the plane cubic, `pK` is `Spec` of `iotaK`. -/
theorem awayι_pK (i : Fin 3) :
    Proj.awayι (gradK k K) (tK k K i) (tK_mem k K i) one_pos ≫ pK k K =
      Spec.map (CommRingCat.ofHom (iotaK k K i)) := by
  have h1 := Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projMap
    (polyGrading K 2) (gradK k K) (quotientMk (polyGrading K 2) (cubicIdealK k K))
    (Stacks.ProjQuotientChartIdeal.irrelevant_le_map_quotientMk _ _) one_pos (X_mem_one K 2 i) (tK_mem k K i) rfl
    (Away.map (quotPsi K 2 (cubicIdealK k K)) (X i)) (fun n a ha ha' => Away.map_mk _ _ _ _ _ _)
  have h2 := Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff K 2 i
  change Proj.awayι (gradK k K) (tK k K i) (tK_mem k K i) one_pos ≫
    (Proj.map (quotientMk (polyGrading K 2) (cubicIdealK k K))
      (Stacks.ProjQuotientChartIdeal.irrelevant_le_map_quotientMk _ _) ≫ projToSpecCoeff K 2) = _
  rw [← Category.assoc, h1, Category.assoc, h2, ← Spec.map_comp]
  rfl

/-- On the chart `D₊(T̄ᵢ)`, `projMapK` is `Spec` of `thetaK`. -/
theorem awayι_projMapK (i : Fin 3) :
    Proj.awayι (gradK k K) (tK k K i) (tK_mem k K i) one_pos ≫ projMapK k K =
      Spec.map (CommRingCat.ofHom (thetaK k K i)) ≫
        Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos :=
  Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projMap _ _ (psiK k K)
    (Stacks.AlgebraicGeometry.ProjShared.irrelevant_le_map_of_mem_span _ _ (psiK k K) (psiK_span k K)) one_pos
    (coordT_mem k i) (tK_mem k K i) (psiK_coordT k K i) (thetaK k K i) (fun n a ha ha' => thetaK_mk k K i n a ha ha')

theorem isPullback_awayι_projMapK (i : Fin 3) :
    IsPullback (Proj.awayι (gradK k K) (tK k K i) (tK_mem k K i) one_pos)
      (Spec.map (CommRingCat.ofHom (thetaK k K i))) (projMapK k K)
      (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos) :=
  Stacks.AlgebraicGeometry.ProjBaseChange.isPullback_awayι_projMap _ _ (psiK k K)
    (Stacks.AlgebraicGeometry.ProjShared.irrelevant_le_map_of_mem_span _ _ (psiK k K) (psiK_span k K))
    one_pos (coordT_mem k i) (tK_mem k K i) (psiK_coordT k K i) (thetaK k K i)
    (fun n a ha ha' => thetaK_mk k K i n a ha ha')

/-- `thetaK` and `iotaK` agree on `R`: both send `r` to `[r_K]`. -/
theorem thetaK_chartStr (i : Fin 3) :
    (thetaK k K i).comp (chartStr k i) = (iotaK k K i).comp (algebraMap (Coord k) K) := by
  rw [← chartPsi_includeLeft, ← chartPsi_includeRight, RingHom.comp_assoc, RingHom.comp_assoc]
  congr 1
  exact Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap

/-- The charts `D₊(T̄ᵢ)` cover the plane cubic. -/
theorem iSup_basicOpen_tK : ⨆ i : Fin 3, Proj.basicOpen (gradK k K) (tK k K i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  have h1 := Stacks.ProjQuotientChartIdeal.irrelevant_le_map_quotientMk (polyGrading K 2) (cubicIdealK k K)
  refine le_trans (toIdeal_le_toIdeal_iff.2 h1) ?_
  rw [toIdeal_map_quotientMk]
  refine le_trans (Ideal.map_mono (irrelevant_le_span_X K 2)) ?_
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

/-- **`projMapK` lies over `Spec K ⟶ U`.** -/
theorem projMapK_toU :
    projMapK k K ≫ toU' k = pK k K ≫ Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K)) := by
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  have hx : x ∈ (⨆ i : Fin 3, Proj.basicOpen (gradK k K) (tK k K i)) := by
    rw [iSup_basicOpen_tK]; trivial
  rw [TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨Proj.basicOpen (gradK k K) (tK k K i), hi, ?_⟩
  have hU : (Proj.basicOpen (gradK k K) (tK k K i)).ι =
      (Proj.basicOpenIsoSpec (gradK k K) (tK k K i) (tK_mem k K i) one_pos).hom ≫
        Proj.awayι (gradK k K) (tK k K i) (tK_mem k K i) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [hU, Category.assoc, Category.assoc]
  congr 1
  rw [← Category.assoc, awayι_projMapK, Category.assoc, awayι_toU, ← Category.assoc, awayι_pK,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, thetaK_chartStr]

end Charts

/-! ## `E ×_U Spec K ≅ Proj (K[X, Y, Z]/(F_K))` -/

section Main

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra (Coord k) K]

attribute [local instance] chartAlgebra

/-- The comparison `Proj (K[X, Y, Z]/(F_K)) ⟶ E ×_U Spec K`. -/
abbrev compareK : AlgebraicGeometry.Proj (gradK k K) ⟶ fibreK k K :=
  pullback.lift (projMapK k K) (pK k K) (projMapK_toU k K)

set_option maxHeartbeats 800000 in
theorem compareK_isIso : IsIso (compareK k K) := by
  choose g hg hgs using exists_chart' k K
  refine Stacks.AlgebraicGeometry.ProjBaseChange.isIso_of_isPullback_cover (compareK k K)
    (fun i : Fin 3 => (fibreFst k K) ⁻¹ᵁ Proj.basicOpen (curveGrading k) (coordT k i))
    (Scheme.Hom.iSup_preimage_eq_top _ (iSup_basicOpen_coordT k))
    (fun i => Spec (.of (Away (curveGrading k) (coordT k i) ⊗[Coord k] K))) g
    (fun i => MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hg i).flip inferInstance) (fun i => ?_)
    (fun i => Spec (.of (Away (gradK k K) (tK k K i))))
    (fun i => Proj.awayι (gradK k K) (tK k K i) (tK_mem k K i) one_pos)
    (fun i => Spec.map (CommRingCat.ofHom (chartPsi k K i).toRingHom)) (fun i => ?_) (fun i => ?_)
  · have := range_of_isPullback (inferInstance : IsOpenImmersion
      (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos)) (hg i)
    rw [← Scheme.Hom.coe_opensRange (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos),
      Proj.opensRange_awayι] at this
    exact this
  · have hl : Spec.map (CommRingCat.ofHom (chartPsi k K i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
          Spec.map (CommRingCat.ofHom (thetaK k K i)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, chartPsi_includeLeft]
    have hr : Spec.map (CommRingCat.ofHom (chartPsi k K i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
          K →+* Away (curveGrading k) (coordT k i) ⊗[Coord k] K)) =
          Spec.map (CommRingCat.ofHom (iotaK k K i)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, chartPsi_includeRight]
    refine IsPullback.of_bot ?_ ?_ (hg i)
    · rw [hl]
      have h := isPullback_awayι_projMapK k K i
      rw [← pullback.lift_fst (projMapK k K) (pK k K) (projMapK_toU k K)] at h
      exact h
    · have e1 : compareK k K ≫ pullback.fst (toU k) (Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K))) =
          projMapK k K := pullback.lift_fst _ _ _
      have e2 : compareK k K ≫ pullback.snd (toU k) (Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K))) =
          pK k K := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · have e1' : compareK k K ≫ fibreFst k K = projMapK k K := pullback.lift_fst _ _ _
        change (Proj.awayι (gradK k K) (tK k K i) (tK_mem k K i) one_pos ≫ compareK k K) ≫ fibreFst k K =
          (Spec.map (CommRingCat.ofHom (chartPsi k K i).toRingHom) ≫ g i) ≫ fibreFst k K
        rw [Category.assoc, Category.assoc, e1', (hg i).w, ← Category.assoc, hl, awayι_projMapK]
      · rw [Category.assoc, Category.assoc, e2, hgs i, hr, awayι_pK]
  · have : IsIso (CommRingCat.ofHom (chartPsi k K i).toRingHom) :=
      ⟨⟨CommRingCat.ofHom (chartPsi k K i).symm.toRingHom,
        CommRingCat.hom_ext (RingHom.ext fun x => (chartPsi k K i).symm_apply_apply x),
        CommRingCat.hom_ext (RingHom.ext fun x => (chartPsi k K i).apply_symm_apply x)⟩⟩
    infer_instance

/-- **The base change of the universal curve to a field-valued point is the plane cubic**: the square
`Proj (K[X, Y, Z]/(F_K)) → E`, `→ Spec K`, over `E → U ← Spec K` is a pullback. -/
theorem isPullback_projMapK :
    IsPullback (projMapK k K) (pK k K) (toU k) (Spec.map (CommRingCat.ofHom (algebraMap (Coord k) K))) := by
  exact IsPullback.of_iso_pullback ⟨projMapK_toU k K⟩ (@asIso _ _ _ _ (compareK k K) (compareK_isIso k K))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- **Every fibre of the universal curve has genus one.** For every field `L` and every morphism `g : Spec L ⟶ U`,
the fibre `E ×_U Spec L → Spec L` has genus `dim_L H¹(𝒪) = 1`: it is the plane cubic `Proj (L[X, Y, Z]/(F_L))`
(`isPullback_projMapK`), whose genus is `(3 − 1)(3 − 2)/2 = 1` (`genus_pK`), and the genus is unchanged by an
isomorphism over `Spec L` (the port's `genus_baseChange`). No hypothesis on `k` or `L`. -/
theorem genus_fibre (L : Type u) [Field L] (g : Spec (.of L) ⟶ Spec (.of (Coord k))) :
    genus (pullback.snd (toU k) g) = 1 := by
  let _ : Algebra (Coord k) L := (Spec.preimage g).hom.toAlgebra
  have hg : Spec.map (CommRingCat.ofHom (algebraMap (Coord k) L)) = g := Spec.map_preimage g
  have hP := isPullback_projMapK k L
  rw [hg] at hP
  have hprop : IsProper (pullback.snd (toU k) g) :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback (toU k) g) (isProper_toU k)
  have hsq : IsPullback hP.isoPullback.hom (pK k L) (pullback.snd (toU k) g)
      (Spec.map (CommRingCat.ofHom (algebraMap L L))) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hP.isoPullback_hom_snd⟩
  exact (@genus_baseChange L L _ _ _ _ _ hP.isoPullback.hom (pK k L) (pullback.snd (toU k) g) hsq hprop).symm.trans
    (genus_pK k L)

end Main

end RH.WeilFamily
