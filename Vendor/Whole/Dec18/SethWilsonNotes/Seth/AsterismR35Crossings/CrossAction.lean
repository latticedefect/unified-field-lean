import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelSpace

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Cross

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

abbrev embed : C(X, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ

theorem embed_bound (u : C(X, ℝ)) : ‖embed μ u‖ ≤ ‖u‖ := by
  have hm : ‖embed μ‖ ≤ 1 := by
    simpa [measureUnivNNReal] using
      (ContinuousMap.toLp_norm_le (p := 2) (𝕜 := ℝ) (E := ℝ) μ)
  exact ((embed μ).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hm)

def rows (k : C(X × Y, ℝ)) (f : Lp ℝ 2 ν) : C(X, ℝ) :=
  ⟨fun x => ⟪embed ν (k.curry x), f⟫,
    ((embed ν).continuous.comp k.curry.continuous).inner continuous_const⟩

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
theorem rows_eq (k : C(X × Y, ℝ)) (f : Lp ℝ 2 ν) (x : X) :
    rows ν k f x = ∫ y, k (x,y) * f y ∂ν := by
  change ⟪embed ν (k.curry x), f⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(k.curry x).coeFn_toLp (p := 2) (𝕜 := ℝ) ν] with y hy
  change embed ν (k.curry x) y = k (x,y) at hy
  rw [hy, Real.inner_apply]

theorem rows_bound (k : C(X × Y, ℝ)) (f : Lp ℝ 2 ν) :
    ‖embed μ (rows ν k f)‖ ≤ ‖k‖ * ‖f‖ := by
  apply (embed_bound μ _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have hc : ‖k.curry x‖ ≤ ‖k‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => k.norm_coe_le_norm (x,y)
  exact (norm_inner_le_norm (𝕜 := ℝ) (embed ν (k.curry x)) f).trans
    (mul_le_mul_of_nonneg_right ((embed_bound ν _).trans hc) (norm_nonneg _))

def act (k : C(X × Y, ℝ)) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous ({
    toFun := fun f => embed μ (rows ν k f)
    map_add' := by
      intro f g
      rw [← map_add]
      apply congrArg (embed μ)
      ext x
      exact inner_add_right (𝕜 := ℝ) (embed ν (k.curry x)) f g
    map_smul' := by
      intro c f
      change embed μ (rows ν k (c • f)) = c • embed μ (rows ν k f)
      rw [← map_smul]
      apply congrArg (embed μ)
      ext x
      exact inner_smul_right (embed ν (k.curry x)) f c
  } : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 μ) ‖k‖ (rows_bound μ ν k)

theorem act_le (k : C(X × Y, ℝ)) : ‖act μ ν k‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (rows_bound μ ν k)

/-- Continuous kernels give bounded operators between the actual left
and right real L² spaces. The boundary spaces may differ. -/
def operator : C(X × Y, ℝ) →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous ({
    toFun := act μ ν
    map_add' := by
      intro k j
      apply ContinuousLinearMap.ext
      intro f
      change embed μ (rows ν (k + j) f) = embed μ (rows ν k f) + embed μ (rows ν j f)
      rw [← map_add]
      apply congrArg (embed μ)
      ext x
      change ⟪embed ν (k.curry x + j.curry x), f⟫ = ⟪embed ν (k.curry x), f⟫ + ⟪embed ν (j.curry x), f⟫
      rw [map_add, inner_add_left]
    map_smul' := by
      intro c k
      apply ContinuousLinearMap.ext
      intro f
      change embed μ (rows ν (c • k) f) = c • embed μ (rows ν k f)
      rw [← map_smul]
      apply congrArg (embed μ)
      ext x
      change ⟪embed ν (c • k.curry x), f⟫ = c * ⟪embed ν (k.curry x), f⟫
      rw [map_smul, real_inner_smul_left]
  } : C(X × Y, ℝ) →ₗ[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
    1 (fun k => by rw [one_mul]; exact act_le μ ν k)

theorem operator_ae (k : C(X × Y, ℝ)) (f : Lp ℝ 2 ν) :
    ∀ᵐ x ∂μ, operator μ ν k f x = ∫ y, k (x,y) * f y ∂ν := by
  simp_rw [← rows_eq]
  exact (rows ν k f).coeFn_toLp (p := 2) (𝕜 := ℝ) μ

end R35.Cross
